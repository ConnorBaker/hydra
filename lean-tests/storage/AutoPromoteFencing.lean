import HydraCompletionPostgres.Promotion
import HydraCompletionRouting.Provider
import HydraCompletionSQLite.PromotionRoute
import HydraCompletionSql.RouteObservation
import HydraTestSupport.Assertions
import Lean.Data.Json

open Lean (Json fromJson? toJson)
open Hydra.Completion.Promotion
open Hydra.Completion.PromotionRoute (View)
open Hydra.Completion.PromotionRoute.SQLite (openStore)
open Hydra.Agent.RecoveryPostgres.Routing (discoverPromotionRequest?)
open Hydra.TestSupport (require)

private def runCmd (cmd : String) (args : Array String) (env : Array (String × Option String) := #[]) :
    IO IO.Process.Output :=
  IO.Process.output { cmd, args, env }

private def mustRun (label cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO String := do
  let out ← runCmd cmd args env
  require (out.exitCode == 0)
    s!"{label} failed (exit {out.exitCode}): {out.stderr.trimAscii.toString}"
  return out.stdout.trimAscii.toString

private def psqlQuery (psql sock : String) (port : Nat) (db sql : String) : IO String :=
  mustRun s!"psql {db}" psql #[
    "--no-psqlrc", "--tuples-only", "--no-align", "--set", "ON_ERROR_STOP=1",
    "--host", sock, "--port", toString port, "--username", "hydra_fixture",
    "--dbname", db, "--command", sql
  ]

private def makeConn (sock : String) (port : Nat) (db : String) : String :=
  s!"host={sock} port={port} user=hydra_fixture dbname={db}"

private def writeConfig (path : System.FilePath) (systemId : Nat) (oldConn candConn : String)
    (watermarkOffset : Nat) : IO Unit := do
  let req : Request := {
    operation := "initial-op"
    scope := "auto-fence-scope"
    expected := ⟨"primary-a", 0⟩
    candidate := ⟨"standby-b", 1⟩
    watermark := ⟨s!"postgres:{systemId}", watermarkOffset⟩
  }
  let cfg := Json.mkObj [
    ("request", toJson req),
    ("old", toJson oldConn),
    ("candidate", toJson candConn),
    ("systemId", toJson systemId),
    ("sourceTimeline", toJson (1 : Nat))
  ]
  IO.FS.writeFile path cfg.compress

private def writeExecScript (path : System.FilePath) (body : String) : IO System.FilePath := do
  IO.FS.writeFile path s!"#!/bin/sh\n{body}\n"
  IO.setAccessRights path {
    user := { read := true, write := true, execution := true }
    group := { read := true, execution := true }
    other := { read := true, execution := true }
  }
  return path

private def waitFor (label : String) (attempts : Nat) (check : IO Bool) : IO Unit := do
  for _ in [0:attempts] do
    if ← check then return
    IO.sleep 100
  throw (IO.userError s!"timed out waiting for {label}")

private def checkPureDiscovery : IO Unit := do
  require (discoverPromotionRequest? "s" "cand" .unknown |>.isNone)
    "unknown route must not produce a promotion request"
  let active : View := .active ⟨"primary", 3⟩ ⟨"postgres:1", 42⟩
  let some req := discoverPromotionRequest? "s" "cand" active
    | throw (IO.userError "expected dynamic request for active route")
  require (req.expected == ⟨"primary", 3⟩ && req.candidate == ⟨"cand", 4⟩ &&
      req.operation == "auto-promote-epoch-4" && req.watermark == ⟨"postgres:1", 42⟩)
    s!"unexpected discovered request: {repr req}"
  let pending : View := .pending req
  require (discoverPromotionRequest? "s" "other" pending == some req)
    "pending route must return exact pending request"
  require (discoverPromotionRequest? "wrong-scope" "other" pending |>.isNone)
    "pending route must reject mismatched scope"

def main (args : List String) : IO Unit := do
  checkPureDiscovery
  let [promoter, psql, pgBasebackup, pgCtl, initdb, sqlite, rootStr] := args
    | throw (IO.userError "expected PROMOTER PSQL PG_BASEBACKUP PG_CTL INITDB SQLITE TMPDIR")
  let root : System.FilePath := rootStr
  let primaryData := root / "primary"
  let standbyData := root / "standby"
  let primarySock := root / "psock"
  let standbySock := root / "ssock"
  let primaryLog := root / "primary.log"
  let standbyLog := root / "standby.log"
  let routeDb := root / "routes.sqlite"
  let cfgPath := root / "plan.json"
  let primaryPort := 55481
  let standbyPort := 55482
  IO.FS.createDirAll primarySock
  IO.FS.createDirAll standbySock

  let stopCluster (data : System.FilePath) : IO Unit := do
    if ← data.pathExists then
      let _ ← runCmd pgCtl #["-D", data.toString, "-w", "-m", "immediate", "stop"]
      pure ()

  try
    discard <| mustRun "initdb primary" initdb #[
      "-D", primaryData.toString, "--no-locale", "--encoding=UTF8",
      "--auth=trust", "--username=hydra_fixture"
    ]
    let primaryConf ← IO.FS.readFile (primaryData / "postgresql.conf")
    IO.FS.writeFile (primaryData / "postgresql.conf") <|
      primaryConf ++ s!"\nlisten_addresses = ''\nunix_socket_directories = '{primarySock}'\nport = {primaryPort}\nwal_level = replica\nmax_wal_senders = 4\nfsync = on\nhot_standby = on\nsynchronous_commit = on\n"
    discard <| mustRun "start primary" pgCtl #[
      "-D", primaryData.toString, "-w", "-l", primaryLog.toString, "start"
    ]
    let sysIdStr ← psqlQuery psql primarySock.toString primaryPort "postgres"
      "SELECT system_identifier::text FROM pg_catalog.pg_control_system()"
    let some systemId := sysIdStr.toNat?
      | throw (IO.userError s!"invalid system_identifier: {sysIdStr}")
    discard <| psqlQuery psql primarySock.toString primaryPort "postgres"
      "CREATE TABLE IF NOT EXISTS public.fence_probe (id integer PRIMARY KEY, note text NOT NULL)"

    let oldConn := makeConn primarySock.toString primaryPort "postgres"
    let candConn := makeConn standbySock.toString standbyPort "postgres"
    writeConfig cfgPath systemId oldConn candConn 0

    -- Provision initial gate and route at epoch 0.
    discard <| mustRun "provision route" promoter #[
      psql, sqlite, "provision", routeDb.toString, cfgPath.toString
    ]
    let store ← openStore sqlite routeDb
    let initView ← store.observe "auto-fence-scope"
    match initView with
    | .active route _ =>
      require (route == ⟨"primary-a", 0⟩) s!"unexpected initial route: {repr route}"
    | other => throw (IO.userError s!"expected active initial route, got {repr other}")

    -- Basebackup streaming standby.
    discard <| mustRun "pg_basebackup" pgBasebackup #[
      "-D", standbyData.toString, "-h", primarySock.toString, "-p", toString primaryPort,
      "-U", "hydra_fixture", "-X", "stream", "-R", "-c", "fast"
    ]
    let standbyConf ← IO.FS.readFile (standbyData / "postgresql.conf")
    IO.FS.writeFile (standbyData / "postgresql.conf") <|
      standbyConf ++ s!"\nlisten_addresses = ''\nunix_socket_directories = '{standbySock}'\nport = {standbyPort}\nhot_standby = on\nfsync = on\nrecovery_target_timeline = 'current'\n"
    discard <| mustRun "start standby" pgCtl #[
      "-D", standbyData.toString, "-w", "-l", standbyLog.toString, "start"
    ]
    waitFor "standby initial catchup" 100 do
      let caught ← psqlQuery psql standbySock.toString standbyPort "postgres"
        "SELECT pg_is_in_recovery() AND pg_last_wal_replay_lsn() = pg_last_wal_receive_lsn() AND pg_last_wal_replay_lsn() IS NOT NULL"
      return caught == "t"

    let fenceOk ← writeExecScript (root / "fence-ok.sh")
      "printf '{\"systemId\":%s,\"writer\":\"%s\",\"epoch\":%s,\"operation\":\"%s\",\"authority\":\"supervisor-test\",\"confirmation\":\"supervisor-fenced-confirmed\"}\\n' \"$HYDRA_FENCE_SYSTEM_ID\" \"$HYDRA_FENCE_EXPECTED_WRITER\" \"$HYDRA_FENCE_EXPECTED_EPOCH\" \"$HYDRA_FENCE_OPERATION\""
    let fenceFail ← writeExecScript (root / "fence-fail.sh") "exit 1"
    let fenceBad ← writeExecScript (root / "fence-bad.sh")
      "printf '{\"systemId\":%s,\"writer\":\"%s\",\"epoch\":%s,\"operation\":\"%s\",\"authority\":\"supervisor-test\",\"confirmation\":\"primary-timeout-unreachable\"}\\n' \"$HYDRA_FENCE_SYSTEM_ID\" \"$HYDRA_FENCE_EXPECTED_WRITER\" \"$HYDRA_FENCE_EXPECTED_EPOCH\" \"$HYDRA_FENCE_OPERATION\""
    let fenceWrongEpoch ← writeExecScript (root / "fence-wrong-epoch.sh")
      "printf '{\"systemId\":%s,\"writer\":\"%s\",\"epoch\":99,\"operation\":\"%s\",\"authority\":\"supervisor-test\",\"confirmation\":\"supervisor-fenced-confirmed\"}\\n' \"$HYDRA_FENCE_SYSTEM_ID\" \"$HYDRA_FENCE_EXPECTED_WRITER\" \"$HYDRA_FENCE_OPERATION\""
    let fenceShouldNotRun := root / "fence-should-not-run"
    let fenceMarker ← writeExecScript (root / "fence-marker.sh")
      s!"touch '{fenceShouldNotRun}'\nexit 1"

    -- Case 1: pause replay and advance primary WAL so replay_lsn < receive_lsn.
    -- Preflight must refuse BEFORE invoking --fence-command.
    discard <| psqlQuery psql standbySock.toString standbyPort "postgres"
      "SELECT pg_wal_replay_pause()"
    discard <| psqlQuery psql primarySock.toString primaryPort "postgres"
      "INSERT INTO public.fence_probe VALUES (1, 'lag-marker'); SELECT pg_switch_wal();"
    waitFor "standby receive ahead of replay" 100 do
      let lagged ← psqlQuery psql standbySock.toString standbyPort "postgres"
        "SELECT pg_last_wal_replay_lsn() < pg_last_wal_receive_lsn()"
      return lagged == "t"

    let lagRes ← runCmd promoter #[
      psql, sqlite, "promote", "--auto-promote",
      "--fence-command", fenceMarker.toString,
      routeDb.toString, cfgPath.toString
    ]
    require (lagRes.exitCode != 0) "auto-promote must refuse when replay_lsn != receive_lsn"
    require (lagRes.stderr.contains "refusing auto-promotion")
      s!"expected lagging refusal message, got: {lagRes.stderr}"
    require (!(← fenceShouldNotRun.pathExists))
      "auto-promote must not invoke --fence-command when standby preflight fails"
    let stillStandby1 ← psqlQuery psql standbySock.toString standbyPort "postgres"
      "SELECT pg_is_in_recovery()"
    require (stillStandby1 == "t") "standby must remain in recovery after lagging refusal"
    match ← store.observe "auto-fence-scope" with
    | .active route _ =>
      require (route == ⟨"primary-a", 0⟩) s!"lag refusal mutated route: {repr route}"
    | other => throw (IO.userError s!"lag refusal left unexpected route: {repr other}")

    -- Resume replay and wait until caught up.
    discard <| psqlQuery psql standbySock.toString standbyPort "postgres"
      "SELECT pg_wal_replay_resume()"
    waitFor "standby catchup after resume" 100 do
      let caught ← psqlQuery psql standbySock.toString standbyPort "postgres"
        "SELECT pg_last_wal_replay_lsn() = pg_last_wal_receive_lsn()"
      return caught == "t"

    -- Case 2: failing fence command (exit 1) must refuse promotion.
    let failRes ← runCmd promoter #[
      psql, sqlite, "promote", "--auto-promote",
      "--fence-command", fenceFail.toString,
      routeDb.toString, cfgPath.toString
    ]
    require (failRes.exitCode != 0) "auto-promote must refuse when fence command fails"
    require (failRes.stderr.contains "fence command failed")
      s!"expected fence failure message, got: {failRes.stderr}"
    require ((← psqlQuery psql standbySock.toString standbyPort "postgres" "SELECT pg_is_in_recovery()") == "t")
      "standby must remain in recovery after failed fence command"

    -- Case 3: invalid fence confirmation ("timeout") must refuse promotion.
    let badEvRes ← runCmd promoter #[
      psql, sqlite, "promote", "--auto-promote",
      "--fence-command", fenceBad.toString,
      routeDb.toString, cfgPath.toString
    ]
    require (badEvRes.exitCode != 0) "auto-promote must refuse on invalid fence evidence"
    require (badEvRes.stderr.contains "invalid attestation")
      s!"expected invalid attestation message, got: {badEvRes.stderr}"
    require ((← psqlQuery psql standbySock.toString standbyPort "postgres" "SELECT pg_is_in_recovery()") == "t")
      "standby must remain in recovery after invalid fence evidence"

    -- Case 3b: well-formed JSON attestation with mismatched epoch must refuse promotion.
    let wrongEpochRes ← runCmd promoter #[
      psql, sqlite, "promote", "--auto-promote",
      "--fence-command", fenceWrongEpoch.toString,
      routeDb.toString, cfgPath.toString
    ]
    require (wrongEpochRes.exitCode != 0) "auto-promote must refuse attestation with mismatched epoch"
    require (wrongEpochRes.stderr.contains "invalid attestation")
      s!"expected mismatched epoch attestation error, got: {wrongEpochRes.stderr}"
    require ((← psqlQuery psql standbySock.toString standbyPort "postgres" "SELECT pg_is_in_recovery()") == "t")
      "standby must remain in recovery after mismatched epoch attestation"

    -- Stop primary to simulate fencing; ensure standby stays caught up.
    stopCluster primaryData
    waitFor "standby tail steady" 50 do
      let caught ← psqlQuery psql standbySock.toString standbyPort "postgres"
        "SELECT pg_is_in_recovery() AND NOT pg_is_wal_replay_paused() AND pg_last_wal_replay_lsn() = pg_last_wal_receive_lsn()"
      return caught == "t"

    -- Case 4: clean --watch --auto-promote --fence-command promotes epoch 0 -> 1.
    let okOut ← mustRun "clean auto-promote" promoter #[
      psql, sqlite, "promote", "--watch", "--interval", "100", "--auto-promote",
      "--fence-command", fenceOk.toString,
      routeDb.toString, cfgPath.toString
    ]
    let receiptJson ← IO.ofExcept (Json.parse okOut)
    let receipt : Receipt ← IO.ofExcept (fromJson? receiptJson)
    require (receipt.request.operation == "auto-promote-epoch-1")
      s!"expected dynamic operation auto-promote-epoch-1, got {receipt.request.operation}"
    require (receipt.request.expected == ⟨"primary-a", 0⟩ &&
        receipt.request.candidate == ⟨"standby-b", 1⟩)
      s!"unexpected receipt routes: {repr receipt.request}"
    require ((← psqlQuery psql standbySock.toString standbyPort "postgres" "SELECT pg_is_in_recovery()") == "f")
      "standby should be promoted after clean auto-promote"
    let afterView ← store.observe "auto-fence-scope"
    match afterView with
    | .active route _ =>
      require (route == ⟨"standby-b", 1⟩) s!"expected active standby-b epoch 1, got {repr route}"
    | other => throw (IO.userError s!"expected active route after promotion, got {repr other}")
    let gateReleased ← psqlQuery psql standbySock.toString standbyPort "postgres"
      "SELECT EXISTS (SELECT 1 FROM hydra_authority_gate.routes WHERE writer = 'standby-b' AND epoch = 1 AND accepting)"
    require (gateReleased == "t")
      s!"expected promoted standby gate released for standby-b epoch 1, got {gateReleased}"
    let some nextReq := discoverPromotionRequest? "auto-fence-scope" "standby-c" afterView
      | throw (IO.userError "expected next epoch request after promotion")
    require (nextReq.expected.epoch == 1 && nextReq.candidate.epoch == 2 &&
        nextReq.operation == "auto-promote-epoch-2")
      s!"unexpected post-promotion dynamic request: {repr nextReq}"
    IO.println "AutoPromoteFencing: OK"
  finally
    stopCluster standbyData
    stopCluster primaryData
