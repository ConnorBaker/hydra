-- Included only by fleet-observer.sql in its owner transaction. Format 7
-- commits to the enrollment, selected report and ordered page bytes separately.
-- Consumers compare these across services, not just row counts. An invalid or
-- missing delivery is never proof of settlement. No raw row access is granted.
\if :fleet_source
CREATE VIEW hydra_fleet_observer._delivery_rows (invocation, enrollment, selection, pages, extra, valid)
  WITH (security_barrier) AS
  SELECT invocation,
         jsonb_build_array(invocation::text, encode(scope,'hex'), encode(submission,'hex'), encode(binding,'hex')),
         NULL::jsonb, NULL::jsonb,
         to_jsonb(encode(sha256(convert_to(jsonb_build_array(convert_from(scope,'UTF8'),
           jsonb_build_array(encode(trigger_id,'hex'),jsonb_build_array(encode(submission,'hex'),encode(binding,'hex'))))::text,
           'UTF8')),'hex')),
         invocation BETWEEN a.lower_bound AND a.upper_bound
         AND count(*) OVER (PARTITION BY scope, trigger_id) = 1
    FROM hydra_jobset_run_registry.runs
    LEFT JOIN hydra_jobset_run_registry.allocation a ON a.singleton;
\elif :fleet_journal
CREATE VIEW hydra_fleet_observer._delivery_rows (invocation, enrollment, selection, pages, extra, valid)
  WITH (security_barrier) AS
  -- A late seal need not be reflected in report_cursor. Check completion
  -- independently even if the retained progress floor predates evaluation.
  SELECT a.invocation, NULL::jsonb, NULL::jsonb,
         jsonb_build_array(history.pages,
             (SELECT convert_from(identity,'UTF8') FROM hydra_evaluation_journal.authority), encode(a.source,'hex')),
         jsonb_build_array(a.number, a.outcome IS NOT NULL, a.next_ordinal,
           encode(sha256(convert_to(jsonb_build_array(jsonb_build_array(history.pages->0),
             (SELECT convert_from(identity,'UTF8') FROM hydra_evaluation_journal.authority), encode(a.source,'hex'))::text,
             'UTF8')),'hex')),
         NOT a.prelaunch AND a.number IN (0,1)
         AND (convert_from(a.outcome,'UTF8')::jsonb = '"completed"'::jsonb
              OR (a.outcome IS NULL AND a.number=0 AND a.next_ordinal=1))
         AND history.complete AND history.n = a.next_ordinal
    FROM hydra_evaluation_journal.attempts a
    CROSS JOIN LATERAL (
      SELECT jsonb_agg(encode(sha256(report),'hex') ORDER BY ordinal) AS pages, count(*) AS n,
             min(ordinal) = 0 AND max(ordinal) = count(*) - 1 AS complete
        FROM hydra_evaluation_journal.reports
        WHERE (invocation,number) = (a.invocation,a.number)
    ) history;
\elif :fleet_ledger
CREATE VIEW hydra_fleet_observer._delivery_rows (invocation, enrollment, selection, pages, extra, valid)
  WITH (security_barrier) AS
  -- A successor must retain the original one-page prefix and select its suffix.
  -- Reconstruct each attributed input from the grant, not from the ticket.
  WITH producers AS (
    -- Every evaluation in this deployment uses a provisioned journal.
    -- JSON true, not a truthy text value. Missing is not a valid flag.
    SELECT g.*, producer, input.source,
           input.attributed AND producer->'requiresAuthority' = 'true'::jsonb AS attributed
      FROM hydra_resource_reserved.recoverable_grants g
      CROSS JOIN LATERAL (
        SELECT (convert_from(g.descriptor,'UTF8')::jsonb ->> 'work')::jsonb AS producer
      ) charged
      CROSS JOIN LATERAL (
        SELECT '00' || encode(convert_to('hydra.jobset-operation.v1','UTF8'),'hex')
               || string_agg(lpad(to_hex(value::int),2,'0'), '' ORDER BY ordinal)
               || encode(convert_to(producer->>'profileBinding','UTF8'),'hex') AS source,
               count(*) = 32 AND bool_and(value::int BETWEEN 0 AND 255) AS attributed
          FROM jsonb_array_elements_text(producer->'operation') WITH ORDINALITY bytes(value, ordinal)
      ) input
     WHERE g.assignment IS NOT NULL
  )
  SELECT r.request_id,
         jsonb_build_array(e->>'invocation', e->>'scope', e->>'request', e->>'binding'),
         CASE WHEN g.assignment = 0 THEN
           jsonb_build_array(r.request_id::text, r.generation::text, g.operation::text, g.assignment::text,
                             g.claimant::text, convert_from(g.descriptor,'UTF8'), encode(p.policy,'hex'),
                             rr.ordinal::text, convert_from(rr.name,'UTF8')::jsonb, convert_from(rr.report,'UTF8'),
                             g.producer->>'authority', g.source)
         ELSE jsonb_build_array(d.child::text, t->>'citation') END,
         jsonb_build_array(CASE WHEN g.assignment = 0 THEN history.pages
                                ELSE history.pages || to_jsonb(encode(sha256(convert_to(suffix,'UTF8')),'hex')) END,
                           g.producer->>'authority', g.source),
         CASE WHEN g.assignment = 1 THEN jsonb_build_array(
           encode(sha256(convert_to((t->'trigger')::text,'UTF8')),'hex'),
           CASE WHEN pr.mode IN ('journal-quiescent','external-termination') THEN pr.mode END,
           encode(sha256(convert_to(jsonb_build_array(history.pages, a.producer->>'authority', a.source)::text,'UTF8')),'hex'),
           encode(sha256(convert_to(jsonb_build_array('retirement', pr.request_id, pr.generation,
             pr.predecessor, pr.successor, pr.mode, encode(pr.evidence,'hex'))::text,'UTF8')),'hex')) END,
         document.policy->>0 = 'managed-first-report-group-v2' AND jsonb_typeof(route.selected_name) = 'array'
         AND r.generation = 0 AND r.state = 'succeeded' AND a.expected IS NULL
         AND e->>'invocation' = r.request_id::text AND e->>'number' = '0'
         AND a.producer->>'invocation' = r.request_id::text AND a.producer->>'attempt' = '0'
         AND a.producer->>'authority' <> '' AND a.attributed AND a.source IS NOT NULL
         AND c.pending IS NULL AND c.frontier = rr.ordinal + 1
         AND history.complete AND history.n = c.frontier
         -- A transferred selection may exist only in its immutable
         -- ticket. If a second cursor is present it must belong to the
         -- winner, contain that exact history and have nothing pending.
         -- A refused proposal may never own a cursor.
         AND NOT EXISTS (
           SELECT FROM hydra_resource_reserved.report_cursor other
            WHERE (other.request_id,other.generation) = (r.request_id,r.generation)
              AND other.operation <> a.operation
              AND (g.assignment = 1 AND other.operation = g.operation
                   AND other.pending IS NULL AND other.frontier = 2
                   AND ((other.total IS NULL AND other.outcome IS NULL) OR
                        (other.total = 2 AND convert_from(other.outcome,'UTF8')::jsonb = '"completed"'::jsonb))
                   AND (SELECT jsonb_agg(jsonb_build_array(ordinal,convert_from(report,'UTF8'),
                                                            convert_from(name,'UTF8')::jsonb) ORDER BY ordinal)
                          FROM hydra_resource_reserved.report_rows copy
                         WHERE (copy.request_id,copy.generation,copy.operation) =
                               (other.request_id,other.generation,other.operation)) =
                       jsonb_build_array(jsonb_build_array(0,convert_from(rr.report,'UTF8'),convert_from(rr.name,'UTF8')::jsonb),
                                         jsonb_build_array(1,suffix,route.selected_name))) IS NOT TRUE
         )
         AND (SELECT count(*) FROM producers other WHERE (other.request_id,other.generation) =
              (r.request_id,r.generation)) = g.assignment + 1
         AND CASE WHEN g.assignment = 0 THEN
           x.request_id IS NULL AND sel.request_id IS NULL AND pr.request_id IS NULL AND d.child IS NULL
           AND ((c.total IS NULL AND c.outcome IS NULL) OR
                (c.total = c.frontier AND convert_from(c.outcome,'UTF8')::jsonb = '"completed"'::jsonb))
           AND history.jobs = 1 AND convert_from(rr.name,'UTF8')::jsonb = route.selected_name
         WHEN g.assignment = 1 THEN
           g.expected = '0' AND g.attributed AND g.source IS NOT NULL
           AND g.producer->>'authority' <> a.producer->>'authority'
           AND g.producer->>'invocation' = r.request_id::text AND g.producer->>'attempt' = '1'
           AND c.total IS NULL AND c.outcome IS NULL AND c.frontier = 1 AND history.jobs = 0
           AND (x.predecessor,x.successor) = (a.operation,g.operation)
           AND (pr.predecessor,pr.successor) = (x.predecessor,x.successor)
           AND CASE pr.mode
             WHEN 'external-termination' THEN proof ~ '^host-terminated:([A-Za-z0-9._-]{1,128}:){3}[A-Za-z0-9._-]{1,128}$'
               AND (split_part(proof,':',2) || ':' || split_part(proof,':',3) || ':' || split_part(proof,':',5))
                     !~* '(timeout|timed[-_]?out|health[-_]?check|unreachable|probe[-_]failed|heartbeat|liveness|readiness)'
               AND split_part(proof,':',4) = 'eval-' || substr(a.producer->>'authority',18,32)
             WHEN 'journal-quiescent' THEN convert_from(pr.evidence,'UTF8')::jsonb = terminal
             ELSE false END
           AND t->>'version' = 'successor-selection-v1'
           AND t->'parent' = jsonb_build_array(r.request_id::text, r.generation::text)
           AND t->>'policy' = encode(p.policy,'hex')
           AND t->'original' = jsonb_build_array(a.operation::text, convert_from(a.descriptor,'UTF8'))
           AND t->'successor' = jsonb_build_array(g.operation::text, convert_from(g.descriptor,'UTF8'))
           AND convert_from(x.evidence,'UTF8')::jsonb = jsonb_build_array('report-successor-v1',
             jsonb_build_array(t->'policy',jsonb_build_array(t->'trigger',jsonb_build_array(
               jsonb_build_array(t #> '{original,1}',t #> '{successor,1}'),t #> '{retained,rows}'))))
           AND t->'retained' = jsonb_build_object('start',0,'rows',retained,'marker',NULL)
           AND t #> '{compared,start}' = '0'::jsonb AND t #> '{compared,rows}' = retained
           AND t #> '{suffix,start}' = '1'::jsonb AND t #> '{suffix,rows}' = jsonb_build_array(jsonb_build_array(1,suffix))
           AND t #> '{suffix,marker}' IN ('null'::jsonb,terminal)
           AND t #> '{compared,marker}' IN ('null'::jsonb,t #> '{suffix,marker}')
           AND suffix::jsonb->'attrPath' = route.selected_name AND d.child IS NOT NULL
           AND item->'managedEvaluation' = jsonb_build_array(t->'policy',t->'parent')
           AND item->'firstEvaluation' = jsonb_build_array(g.claimant::text,jsonb_build_array(convert_from(g.descriptor,'UTF8'),suffix))
           AND item->'predecessorEvaluation' = jsonb_build_array(a.operation::text,jsonb_build_array(a.claimant::text,convert_from(a.descriptor,'UTF8')))
           AND item #>> '{headlessReport,operation}' = g.operation::text
           AND item #>> '{headlessReport,authority}' = g.producer->>'authority'
           AND item #>> '{headlessReport,binding}' = g.source
           AND item #>> '{headlessReport,ordinal}' = '1'
           AND item #>> '{headlessReport,assignment}' = '1'
         ELSE false END
    FROM hydra_resource_reserved.recoverable_requests r
    LEFT JOIN producers g ON (g.request_id,g.generation,g.operation) = (r.request_id,r.generation,r.winning_operation)
    LEFT JOIN producers a ON (a.request_id,a.generation,a.assignment) = (r.request_id,r.generation,0)
    LEFT JOIN hydra_resource_reserved.report_successors x ON (x.request_id,x.generation) = (r.request_id,r.generation)
    LEFT JOIN hydra_resource_reserved.predecessor_retirements pr ON (pr.request_id,pr.generation) = (r.request_id,r.generation)
    LEFT JOIN hydra_resource_reserved.successor_selection sel ON (sel.request_id,sel.generation) = (r.request_id,r.generation)
    LEFT JOIN hydra_resource_reserved.successor_delivery d ON (d.request_id,d.generation) = (r.request_id,r.generation)
    LEFT JOIN (SELECT request_id, generation, operation,
                      convert_from(evidence,'UTF8')::jsonb #> '{original,evaluation}' AS e
                 FROM hydra_resource_reserved.proposal_enrollment) enrolled
      ON (enrolled.request_id,enrolled.generation,enrolled.operation) = (a.request_id,a.generation,a.operation)
    LEFT JOIN hydra_resource_reserved.report_cursor c
      ON (c.request_id,c.generation,c.operation) = (a.request_id,a.generation,a.operation)
    LEFT JOIN hydra_resource_reserved.report_rows rr
      ON (rr.request_id,rr.generation,rr.operation,rr.ordinal) = (c.request_id,c.generation,c.operation,c.frontier-1)
    LEFT JOIN hydra_resource_reserved.report_policy p ON p.singleton
    CROSS JOIN LATERAL (SELECT convert_from(p.policy,'UTF8')::jsonb AS policy) document
    CROSS JOIN LATERAL (SELECT document.policy #> '{1,1,1,name}' AS selected_name) route
    CROSS JOIN LATERAL (
      SELECT jsonb_agg(encode(sha256(report),'hex') ORDER BY ordinal) AS pages, count(*) AS n,
             count(*) FILTER (WHERE convert_from(name,'UTF8')::jsonb = route.selected_name) AS jobs,
             min(ordinal) = 0 AND max(ordinal) = count(*) - 1
             AND bool_and((convert_from(name,'UTF8')::jsonb =
                           convert_from(report,'UTF8')::jsonb -> 'attrPath') IS TRUE) AS complete
        FROM hydra_resource_reserved.report_rows
        WHERE (request_id,generation,operation) = (a.request_id,a.generation,a.operation)
    ) history
    CROSS JOIN LATERAL (SELECT convert_from(sel.ticket,'UTF8')::jsonb AS t,
       convert_from(pr.evidence,'UTF8') AS proof,
       jsonb_build_array(jsonb_build_array(0,convert_from(rr.report,'UTF8'))) AS retained,
       jsonb_build_array(2,encode(convert_to('"completed"','UTF8'),'hex')) AS terminal) ticket
    CROSS JOIN LATERAL (SELECT t #>> '{suffix,rows,0,1}' AS suffix,
       convert_from(decode(t->>'citation','hex'),'UTF8')::jsonb AS item) accepted;
\elif :fleet_managed
CREATE VIEW hydra_fleet_observer._delivery_rows (invocation, enrollment, selection, pages, extra, valid)
  WITH (security_barrier) AS
  -- Match the exact raw report and the original evaluator assignment in
  -- the citation, even if the build subsequently moved to another worker.
  SELECT b.invocation, NULL::jsonb,
         CASE WHEN item ? 'predecessorEvaluation' THEN jsonb_build_array(b.request_id::text,encode(b.evidence,'hex'))
         ELSE jsonb_build_array(item #>> '{managedEvaluation,1,0}', item #>> '{managedEvaluation,1,1}',
                           item #>> '{headlessReport,operation}', item #>> '{headlessReport,assignment}',
                           item #>> '{firstEvaluation,0}', item #>> '{firstEvaluation,1,0}',
                           item #>> '{managedEvaluation,0}', b.ordinal, convert_from(b.name,'UTF8')::jsonb,
                           item #>> '{firstEvaluation,1,1}',
                           item #>> '{headlessReport,authority}', item #>> '{headlessReport,binding}') END,
         NULL::jsonb, NULL::jsonb,
         b.attempt = 0 AND policy->>0 = 'managed-first-report-group-v2'
         AND convert_from(b.name,'UTF8')::jsonb = rule->'name'
         AND b.selection = convert_to(rule->>'output','UTF8')
         AND item #>> '{managedEvaluation,1,0}' = b.invocation::text
         AND item #>> '{headlessReport,invocation}' = b.invocation::text
         AND item #>> '{headlessReport,attempt}' = item #>> '{headlessReport,assignment}' AND item #>> '{headlessReport,ordinal}' = b.ordinal
         AND item #> '{headlessReport,name}' = convert_from(b.name,'UTF8')::jsonb
         AND item #>> '{headlessReport,output}' = rule->>'output'
         AND item #>> '{headlessReport,assignment}' = CASE WHEN item ? 'predecessorEvaluation' THEN '1' ELSE '0' END
         AND item #>> '{headlessReport,derivation}' = drv
         -- One input-addressed output must already be known at evaluation.
         -- A missing or deferred path is not evidence for this maintenance check.
         AND outputs = jsonb_build_object(rule->>'output', native #>> '{result,path}')
         AND item #> '{headlessReport,outputs}' =
             jsonb_build_array(jsonb_build_array(rule->>'output', outputs->(rule->>'output')))
         AND r.generation = 0 AND r.state = 'succeeded'
         -- A matching child citation and a joined launch do not identify
         -- the work. Bind both the winning grant and its native V2 result.
         AND EXISTS (SELECT FROM jsonb_array_elements(rule->'placements') p
                     WHERE p->>'claimant'=g.claimant::text AND p->>'operation'=g.operation::text
                       AND p->'demand' = convert_from(g.descriptor,'UTF8')::jsonb->'demand')
         AND starts_with(work, 'hydra-realization:1:')
         AND substring(work FROM length('hydra-realization:1:') + 1)::jsonb = jsonb_build_object(
           'derivationPath', drv, 'outputName', rule->>'output', 'outputPath', outputs->>(rule->>'output'),
           'profile', (SELECT p->>'profile' FROM jsonb_array_elements(rule->'placements') p
                       WHERE p->>'claimant'=g.claimant::text AND p->>'operation'=g.operation::text),
           'originStore', 'local', 'targetStore', 'local', 'storeDir', '/nix/store')
         AND native->'version' = '2'::jsonb
         AND native->'binding' = jsonb_build_object(
           'request', g.request_id::text, 'generation', g.generation::text,
           'operation', g.operation::text, 'claimant', g.claimant::text,
           'assignment', g.assignment, 'descriptor', convert_from(g.descriptor,'UTF8'))
         AND native #>> '{result,derivationPath}' = drv AND native #>> '{result,outputName}' = rule->>'output'
         AND native #>> '{result,targetStore}' = 'local' AND native #>> '{result,storeDir}' = '/nix/store'
         AND native #>> '{result,path}' ~ '^/nix/store/[0-9abcdfghijklmnpqrsvwxyz]{32}-[a-zA-Z0-9+._?=-]+$'
         AND jsonb_typeof(native #> '{result,narHash}') = 'string' AND native #>> '{result,narHash}' <> ''
         AND jsonb_typeof(native #> '{result,narSize}') = 'number' AND native #>> '{result,narSize}' ~ '^[1-9][0-9]*$'
         AND jsonb_typeof(native->'closureSha256') = 'string'
         AND native->>'closureSha256' ~ '^[0-9a-f]{64}$'
         AND l.state = 'retired-claimed' AND octet_length(l.instance) > 0
         AND l.quiet_evidence = convert_to('whole-action-joined','UTF8')
         -- Refused proposals have no assignment. The other receipts must
         -- form one contiguous chain from zero to the native winner. The
         -- store enforces unique nonnegative integral assignment numbers.
         AND g.expected IS NOT DISTINCT FROM CASE WHEN g.assignment > 0 THEN (g.assignment-1)::text END
         AND g.assignment = (
           SELECT count(*) FROM hydra_resource_reserved.recoverable_grants other
            WHERE (other.request_id,other.generation) = (r.request_id,r.generation)
              AND other.assignment IS NOT NULL AND other.operation <> r.winning_operation
         )
         AND NOT EXISTS (
           SELECT FROM hydra_resource_reserved.recoverable_grants prior
             LEFT JOIN hydra_resource_reserved.launches old USING (request_id,generation,assignment)
             CROSS JOIN LATERAL (SELECT convert_from(old.quiet_evidence,'UTF8') AS proof) retirement
            WHERE (prior.request_id,prior.generation) = (r.request_id,r.generation)
              AND prior.assignment IS NOT NULL AND prior.operation <> r.winning_operation
              AND (prior.assignment < g.assignment
                   AND prior.expected IS NOT DISTINCT FROM CASE WHEN prior.assignment > 0 THEN (prior.assignment-1)::text END
                   AND EXISTS (SELECT FROM jsonb_array_elements(rule->'placements') p
                               WHERE p->>'claimant'=prior.claimant::text AND p->>'operation'=prior.operation::text
                                 AND p->'demand' = convert_from(prior.descriptor,'UTF8')::jsonb->'demand')
                   AND (convert_from(prior.descriptor,'UTF8')::jsonb ->> 'work') = work
                   AND ((old.state = 'retired-unused' AND old.instance IS NULL AND proof IS NULL)
                     OR (old.state = 'retired-claimed' AND octet_length(old.instance) > 0
                       AND (proof = 'whole-action-joined' OR (
                         -- Shape and actor only. Never infer or issue a
                         -- termination from a failed health check.
                         proof ~ '^host-terminated:([A-Za-z0-9._-]{1,128}:){3}[A-Za-z0-9._-]{1,128}$'
                         AND (split_part(proof,':',2) || ':' || split_part(proof,':',3) || ':' || split_part(proof,':',5))
                               !~* '(timeout|timed[-_]?out|health[-_]?check|unreachable|probe[-_]failed|heartbeat|liveness|readiness)'
                         AND split_part(proof,':',4) = convert_from(old.instance,'UTF8')
                       ))))) IS NOT TRUE
         )
    FROM (SELECT *, convert_from(evidence,'UTF8')::jsonb AS item
            FROM hydra_realization_registration.bindings) b
    FULL JOIN hydra_resource_reserved.recoverable_requests r ON r.request_id = b.request_id
    LEFT JOIN hydra_resource_reserved.recoverable_grants g
      ON (g.request_id,g.generation,g.operation) = (r.request_id,r.generation,r.winning_operation)
    LEFT JOIN hydra_resource_reserved.launches l
      ON (l.request_id,l.generation,l.assignment) = (g.request_id,g.generation,g.assignment)
    CROSS JOIN LATERAL (SELECT convert_from(decode(item #>> '{managedEvaluation,0}','hex'),'UTF8')::jsonb AS policy) doc
    CROSS JOIN LATERAL (SELECT policy #> '{1,1,1}' AS rule) route
    CROSS JOIN LATERAL (
      SELECT (item #>> '{firstEvaluation,1,1}')::jsonb ->> 'drvPath' AS drv,
             (item #>> '{firstEvaluation,1,1}')::jsonb -> 'outputs' AS outputs,
             convert_from(g.descriptor,'UTF8')::jsonb ->> 'work' AS work,
             CASE WHEN r.state = 'succeeded' THEN convert_from(r.success_reference,'UTF8')::jsonb END AS native
    ) winner;
\endif

CREATE VIEW hydra_fleet_observer._delivery WITH (security_barrier) AS
  SELECT jsonb_build_object('format', 7, 'invalid', count(*) FILTER (WHERE valid IS NOT TRUE),
    'tokens', coalesce(jsonb_agg(jsonb_build_array(
      encode(sha256(convert_to(invocation::text,'UTF8')),'hex'),
      encode(sha256(convert_to(enrollment::text,'UTF8')),'hex'),
      encode(sha256(convert_to(selection::text,'UTF8')),'hex'),
      encode(sha256(convert_to(pages::text,'UTF8')),'hex'), extra) ORDER BY invocation), '[]'::jsonb)) AS evidence
    FROM hydra_fleet_observer._delivery_rows;
