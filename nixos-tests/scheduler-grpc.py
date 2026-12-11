import argparse
from concurrent.futures import ThreadPoolExecutor
from threading import Barrier

import grpc

import scheduler_pb2 as pb
from scheduler_pb2_grpc import SchedulerServicer, SchedulerStub, add_SchedulerServicer_to_server


TIMEOUT = 10
EVALUATION = "eval:refs/β"
REALIZATION = "realize:ci.release^debug"
UNPLACEABLE = "realize:ci.oversize^out"


def resources(**amounts):
    return pb.ResourceVector(
        entries=[pb.Resource(name=name, units=str(units)) for name, units in amounts.items()]
    )


def alternative(identity, machine, **demand):
    return pb.Alternative(id=identity, machine=machine, demand=resources(**demand))


def work(identity, kind, *alternatives):
    return pb.PlanningRequest(
        id=identity, kind=kind, alternatives=pb.AlternativeBatch(entries=alternatives)
    )


def snapshot(identity, capacity, held, *work_items):
    return pb.PlanRequest(
        snapshot_id=identity,
        capacity=capacity,
        held=held,
        requests=pb.RequestBatch(entries=work_items),
    )


def choice(request, alternative_id, machine):
    return pb.Selection(request_id=request, alternative_id=alternative_id, machine=machine)


def check_plan(stub, request, *expected):
    reply = stub.Plan(request, timeout=TIMEOUT)
    assert reply.snapshot_id == request.snapshot_id, reply
    assert list(reply.selected.entries) == list(expected), reply
    return reply


def connect(address):
    return grpc.insecure_channel(address, options=(("grpc.use_local_subchannel_pool", 1),))


def check_concurrent(address, cases):
    start = Barrier(len(cases), timeout=TIMEOUT)

    def request_plan(case):
        request, expected = case
        with connect(address) as channel:
            start.wait()
            return check_plan(SchedulerStub(channel), request, *expected)

    with ThreadPoolExecutor(max_workers=len(cases)) as executor:
        return list(executor.map(request_plan, cases))


def check_invalid(stub, request):
    try:
        stub.Plan(request, timeout=TIMEOUT)
    except grpc.RpcError as error:
        assert error.code() == grpc.StatusCode.INVALID_ARGUMENT, error
        assert error.details(), error
    else:
        raise AssertionError("expected invalid Plan input to be rejected")


def check_unit_pool(stub):
    evaluation = work(EVALUATION, pb.EVALUATION, alternative("evaluate", "eval-01", slots=1))
    realization = work(REALIZATION, pb.REALIZATION, alternative("realize", "build-01", slots=1))
    capacity = resources(slots=1)
    busy = snapshot("unit/held", capacity, resources(slots=1), evaluation, realization)
    check_plan(stub, busy)
    idle = snapshot("unit/released", capacity, resources(slots=0), evaluation, realization)
    check_plan(stub, idle, choice(EVALUATION, "evaluate", "eval-01"))
    first_gone = snapshot("unit/inventory-change", capacity, resources(slots=0), realization)
    check_plan(stub, first_gone, choice(REALIZATION, "realize", "build-01"))
    check_plan(stub, busy)


def check_multiple_resources(stub, address, *, replay=False):
    evaluation = work(
        EVALUATION,
        pb.EVALUATION,
        alternative("memory-heavy", "eval-preferred", cpu=1, memory=6),
        alternative("balanced/β", "eval-other", cpu=2, memory=1),
    )
    realization = work(
        REALIZATION,
        pb.REALIZATION,
        alternative("cpu-heavy", "build-preferred", cpu=3),
        alternative("memory-fit", "build-lab/β", cpu=1, memory=3),
    )
    unplaceable = work(
        UNPLACEABLE, pb.REALIZATION, alternative("oversize", "build-oversize", cpu=9, memory=9)
    )
    held = resources(cpu=1, memory=2)
    items = (evaluation, realization, unplaceable)
    baseline = snapshot("inventory/π@2^64", resources(cpu=5, memory=6), held, *items)
    choices = (
        choice(EVALUATION, "balanced/β", "eval-other"),
        choice(REALIZATION, "memory-fit", "build-lab/β"),
    )
    initial = check_plan(stub, baseline, *choices)
    if replay:
        return initial
    more_cpu = snapshot("inventory/more-cpu", resources(cpu=6, memory=6), held, *items)
    cpu_choices = (
        choices[0],
        choice(REALIZATION, "cpu-heavy", "build-preferred"),
    )
    with_more_cpu = check_plan(stub, more_cpu, *cpu_choices)
    concurrent = check_concurrent(address, [(baseline, choices), (more_cpu, cpu_choices)])
    assert concurrent == [initial, with_more_cpu], concurrent
    check_plan(
        stub,
        snapshot("inventory/released", resources(cpu=5, memory=6), resources(cpu=0, memory=0), *items),
        choice(EVALUATION, "memory-heavy", "eval-preferred"),
        choice(REALIZATION, "cpu-heavy", "build-preferred"),
    )
    bad_quantity = pb.PlanRequest()
    bad_quantity.CopyFrom(baseline)
    bad_quantity.held.entries[0].units = "01"
    check_invalid(stub, bad_quantity)
    unavailable_hold = pb.PlanRequest()
    unavailable_hold.CopyFrom(baseline)
    unavailable_hold.held.entries[0].units = "6"
    check_invalid(stub, unavailable_hold)
    missing_hold = pb.PlanRequest()
    missing_hold.CopyFrom(baseline)
    del missing_hold.held.entries[-1]
    check_invalid(stub, missing_hold)
    assert check_plan(stub, baseline, *choices) == initial
    return initial


class ReplyOracle(SchedulerServicer):
    def Plan(self, request, context):
        identity = request.snapshot_id
        requests = request.requests.entries
        if len(requests) != 2 or any(len(item.alternatives.entries) != 1 for item in requests):
            context.abort(grpc.StatusCode.INVALID_ARGUMENT, "unexpected oracle request shape")
        selected = [
            choice(item.id, offer.id, offer.machine)
            for item in requests
            for offer in item.alternatives.entries
        ]
        if identity != "overcapacity":
            selected.pop()
        if identity == "cross-snapshot":
            identity = "different-snapshot"
        elif identity == "wrong-machine":
            selected[0].machine = "unoffered-worker"
        elif identity not in ("valid", "overcapacity"):
            context.abort(grpc.StatusCode.INVALID_ARGUMENT, "unknown oracle scenario")
        return pb.PlanReply(snapshot_id=identity, selected=pb.SelectionBatch(entries=selected))


def serve_reply_oracle(address):
    server = grpc.server(ThreadPoolExecutor(max_workers=2))
    add_SchedulerServicer_to_server(ReplyOracle(), server)
    assert server.add_insecure_port(address) > 0, address
    server.start()
    server.wait_for_termination()


def main():
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--serve-reply-oracle", action="store_true")
    modes.add_argument("--replay", action="store_true")
    parser.add_argument("address")
    args = parser.parse_args()
    if args.serve_reply_oracle:
        serve_reply_oracle(args.address)
        return
    with connect(args.address) as channel:
        stub = SchedulerStub(channel)
        if not args.replay:
            check_unit_pool(stub)
        reply = check_multiple_resources(stub, args.address, replay=args.replay)
    print(reply.SerializeToString(deterministic=True).hex())


if __name__ == "__main__":
    main()
