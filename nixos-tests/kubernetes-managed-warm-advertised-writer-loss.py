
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

    def check_profiles(self):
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
