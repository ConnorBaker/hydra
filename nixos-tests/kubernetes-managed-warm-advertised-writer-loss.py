
class ReplicatedHistories:
    members = {"kube3": kube3, "kube4": kube4, "kube5": kube5}

    def admin(self, database, query):
        # Read the named Pod even when the client Service is still converging.
        answer = postgres_sql(kube2, self.writer[0], query, database, direct=True)
        assert answer is not None, (self.writer, database)
        return answer

    def install(self):
        postgres_install(kube2, tools["operatorManifest"], tools["resources"])
        self.writer = postgres_protect(kube2)
        assert self.writer[1] in self.members
        assert self.admin("postgres", """
            SELECT NOT EXISTS (SELECT FROM pg_roles WHERE rolname IN ('source','ledger','managed','web_reader'))
               AND NOT EXISTS (SELECT FROM pg_database WHERE datname IN ('source','ledger','managed'))
        """) == "t"
        for db in dbs:
            self.admin("postgres", f"CREATE ROLE {db} LOGIN")
            self.admin("postgres", f"CREATE DATABASE {db} OWNER {db}")
        host = get("service/hydra-db-rw")["spec"]["clusterIP"]
        assert host and host not in (tools["database"], worker_ip, evaluation_ip)
        return host

    def install_evaluator(self):
        # The evaluator is outside K3s. Follow the same primary selector via
        # either of two node addresses, independently of coordinator placement.
        selector = get("service/hydra-db-rw")["spec"]["selector"]
        assert selector
        port = tools["journalPort"]
        manifest = settings + "/journal-service.json"
        write(kube2, manifest, {
            "apiVersion": "v1", "kind": "Service", "metadata": {"name": "evaluation-writer"},
            "spec": {"type": "NodePort", "selector": selector, "externalTrafficPolicy": "Cluster",
                     "ports": [{"port": 5432, "nodePort": port}]}})
        kubectl("create", "-f", manifest)
        password = secrets.token_hex(24)
        self.admin("postgres", f"CREATE ROLE evaluator LOGIN PASSWORD '{password}'")
        self.admin("postgres", "CREATE DATABASE evaluator OWNER evaluator")
        self.journal_file = state + "/pg_service.conf"
        write(evaluation_host, self.journal_file,
              f"[evaluator]\nhost={worker_ip},{tools['database']}\nport={port}\n"
              f"dbname=evaluator\nuser=evaluator\npassword={password}\nconnect_timeout=5\ntarget_session_attrs=primary\n")
        self.check_evaluator_route()
        return {"postgresJournal": {"service": "evaluator", "serviceFile": self.journal_file, "epoch": 0},
                "psql": tools["psql"], "publishBeforeAppend": True}

    def check_evaluator_route(self):
        expected = postgres_writer_ip(kube2, self.writer)
        command = shlex.join(["env", "PGSERVICEFILE=" + self.journal_file, tools["psql"],
                              "-XqAtw", "-d", "service=evaluator", "-c",
                              "SELECT host(inet_server_addr()), current_database(), current_user, "
                              "pg_is_in_recovery(), current_setting('transaction_read_only')"])
        evaluation_host.wait_until_succeeds(
            f'test "$({command})" = {quote(f"{expected}|evaluator|evaluator|f|off")}', timeout=timeout)

    def check_evaluator(self):
        evaluation_host.succeed("test ! -e " + quote(state + "/reports.sqlite"))
        assert "--serve-postgres" in evaluation_host.succeed("systemctl show -P ExecStart scheduled-evaluator")
        assert authority.startswith("hydra-journal-v1:") and len(authority.split(":")[1]) == 64
        pin = json.loads(self.admin("evaluator", """
            SELECT json_build_array(convert_from(identity,'UTF8'), convert_from(target,'UTF8')::json, epoch)
              FROM hydra_evaluation_journal.authority WHERE singleton
        """))
        assert pin == [authority, ["evaluator", self.journal_file], 0]

    def check_profiles(self):
        if postgres_evaluator:
            self.check_evaluator_route()
            self.check_evaluator()
        assert get("service/hydra-db-rw")["spec"]["clusterIP"] == pg_host
        expected = postgres_writer_ip(kube2, self.writer)
        for guest, names in ((kube1, ("managed",)), (kube2, dbs)):
            for db in names:
                command = shlex.join(["env", "PGSERVICEFILE=" + tools["profile"], tools["psql"],
                                      "-XqAtw", "-d", "service=" + db, "-c",
                                      "SELECT host(inet_server_addr()), current_database(), current_user, "
                                      "pg_is_in_recovery(), current_setting('transaction_read_only')"])
                guest.wait_until_succeeds(f'test "$({command})" = {quote(f"{expected}|{db}|{db}|f|off")}',
                                          timeout=timedelta(seconds=45))

    def snapshots(self, staging):
        # No scheduler or reconciler is running. Compare these independent
        # reads before the next visit can advance either managed cursor.
        staging.still_open()
        assert saved() == intent and grants("ledger") == "1"
        assert staging.assignment(False) == staging.grant and staging.execution(False) == staging.scope
        assert route == get("service/" + endpoint["name"])["spec"]["clusterIP"]
        worker_pid = kube1.succeed(f"systemctl show {unit} -p MainPID --value").strip()
        assert int(worker_pid) > 0
        histories = []
        for db, pin in (("ledger", evaluator), ("managed", destination)):
            rows = json.loads(self.admin(db, """
                SELECT json_build_array(encode(uuid_send(p.lineage), 'hex'),p,g,s,r)
                  FROM hydra_resource_reserved.pool p, hydra_resource_reserved.recoverable_grants g
                  JOIN hydra_resource_reserved.slot_grants s USING (request_id,generation,operation)
                  JOIN hydra_resource_reserved.recoverable_requests r USING (request_id,generation)
                 WHERE p.singleton AND r.winning_operation=g.operation
            """))
            assert rows[0] == pin["ledgerHistory"]
            histories.append(rows)
        directory = json.loads(self.admin("managed", """
            SELECT json_build_object('fleet',f,'pin',p,'directory',d,'admitted',w,
                'route',json_build_array(d.revision,convert_from(d.worker,'UTF8'),
                         convert_from(d.host,'UTF8'),d.port,d.draining),
                'registration',c,'held',h,'binding',b)
              FROM hydra_resource_reserved.warm_fleet f, hydra_executor_directory.pin p,
                   hydra_resource_reserved.registration_cursor c, hydra_resource_reserved.held_cursor h,
                   hydra_realization_registration.bindings b,
                   hydra_resource_reserved.warm_workers w
                   JOIN hydra_executor_directory.roles d ON d.claimant=w.claimant AND octet_length(d.journal)=0
             WHERE w.claimant=19
        """))
        assert directory["route"] == [1, actor, route, 20070, False]
        assert directory["registration"]["revision"] > 0 and directory["held"]["revision"] > 0
        if postgres_evaluator:
            row = self.admin("evaluator", """
                SELECT a.invocation, a.number, a.next_ordinal, a.outcome IS NULL, a.prelaunch,
                       r.ordinal, encode(a.source,'hex'), encode(r.report,'hex')
                  FROM hydra_evaluation_journal.attempts a
                  JOIN hydra_evaluation_journal.reports r USING (invocation, number)
            """)
            assert len(row.splitlines()) == 1 and row.startswith(f"{invocation}|0|1|t|f|0|")
            histories.append(row)
        return worker_pid, histories, directory

    def recover(self, staging):
        with subtest("Lose the synchronous writer after partial input staging and before any claim"):
            self.check_profiles()
            original_rows = self.snapshots(staging)
            assert postgres_quorum_ready(kube2) == self.writer
            self.members[self.writer[1]].crash()
            self.writer = postgres_recover(kube2, self.writer)
            assert self.writer[1] in self.members
            assert self.snapshots(staging) == original_rows
            self.check_profiles()
            assert ready_gateway() == first
            replay()
            # The same valid local input still lacks a current advertisement.
            staging.blocked(narinfo(staging.input), [staging.urls[1]])
            assert kube1.succeed("cat " + quote(staging.input)) == "managed scheduled result\n"
            assert postgres_writer(kube2) == self.writer


replication = ReplicatedHistories()
