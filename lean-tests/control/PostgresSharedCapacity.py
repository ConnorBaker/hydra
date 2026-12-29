"""Observe jobsets sharing one managed worker on a fixed or promoted writer."""

import json
import shlex


def trace_client(work, bash, psql):
    # Each gateway transaction uses a fresh psql. Keep its ordinary stdout,
    # stderr and exit status, with a private transcript per connection.
    trace = work / "transactions"
    trace.mkdir(mode=0o700)
    client = work / "trace-psql"
    client.write_text(f'''#!{bash}
log={shlex.quote(str(trace))}/$$
{shlex.quote(psql)} --log-file="$log" "$@" || exit $?
printf '%s\\n' client-finished >> "$log"
''')
    client.chmod(0o700)
    return str(client)


def observe_reuse(query, schema):
    # Observe the old slot in the transaction that inserts the new one.
    # Never make the new grant conditional on the state we want to test.
    query(f"""
        CREATE TABLE public.reuse (previous numeric, successor numeric, held boolean,
                                   state text, evidence bytea);
        CREATE FUNCTION public.observe_reuse() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN
          INSERT INTO public.reuse
            SELECT g.request_id, NEW.request_id, g.held, l.state, l.quiet_evidence
            FROM {schema}.slot_grants g
            JOIN {schema}.recoverable_grants r USING (request_id, generation, operation)
            JOIN {schema}.launches l USING (request_id, generation, assignment)
            WHERE g.request_id <> NEW.request_id;
          RETURN NULL;
        END;
        $$;
        CREATE TRIGGER observe_reuse AFTER INSERT ON {schema}.slot_grants
          FOR EACH ROW EXECUTE FUNCTION public.observe_reuse();
    """)


def wait_for_refusal(work, query, schema, invocation, until):
    pending = f"""SELECT b.request_id FROM hydra_realization_registration.bindings b
        JOIN {schema}.recoverable_requests q USING (request_id)
        WHERE b.invocation = {invocation} AND q.generation = 0
          AND q.state = 'pending' AND q.winning_operation IS NULL"""
    request = int(until(lambda: query(pending), "the competing jobset's pending realization"))
    call = f"SELECT{schema}.reserve_slot_grant({request},0,"

    def refused():
        for path in (work / "transactions").iterdir():
            raw = path.read_bytes()
            if not raw.endswith(b"client-finished\n"):
                continue
            text = raw.decode()
            lines = [line.strip() for line in text.splitlines()
                     if line.strip() and not line.startswith("/*")]
            if (call in "".join(text.split()) and lines[-6:] == [
                    "reservation-refused", "COMMIT;", "COMMIT", "SELECT 'hydra-journal-committed';",
                    "hydra-journal-committed", "client-finished"]):
                return True
        return False

    until(refused, "a committed refusal of this second request while the first owns the slot")
    assert query(pending) == str(request)
    assert query(f"SELECT held::text FROM {schema}.slot_grants") == "true"
    assert query(f"SELECT count(*) FROM {schema}.recoverable_grants") == "1"
    assert query(f"SELECT count(*) FROM {schema}.launches") == "1"
    return request


def check_reuse(query, schema, invocation, request):
    previous = int(query("SELECT request_id FROM hydra_realization_registration.bindings "
                         f"WHERE invocation = {invocation}"))
    assert query("SELECT previous, successor, held, state, convert_from(evidence, 'UTF8') FROM public.reuse") == (
        f"{previous}|{request}|f|retired-claimed|whole-action-joined")
    assert query(f"SELECT request_id FROM {schema}.slot_grants WHERE held") == str(request)


def paired_executions(query, schema, original):
    # Read all six relations in one snapshot. Each must contain exactly the
    # two executions, including any rows an inner join would otherwise hide.
    invocation = original[0]["invocation"]
    request = original[1]["request_id"]
    tables = json.loads(query(f"""
        SELECT json_build_array(
          (SELECT json_agg(r ORDER BY invocation = {invocation} DESC) FROM hydra_jobset_run_registry.runs r),
          (SELECT json_agg(b ORDER BY invocation = {invocation} DESC) FROM hydra_realization_registration.bindings b),
          (SELECT json_agg(q ORDER BY request_id = {request} DESC) FROM {schema}.recoverable_requests q),
          (SELECT json_agg(g ORDER BY request_id = {request} DESC) FROM {schema}.recoverable_grants g),
          (SELECT json_agg(s ORDER BY request_id = {request} DESC) FROM {schema}.slot_grants s),
          (SELECT json_agg(l ORDER BY request_id = {request} DESC) FROM {schema}.launches l))
    """))
    first, second = zip(*tables, strict=True)
    return list(first), list(second)
