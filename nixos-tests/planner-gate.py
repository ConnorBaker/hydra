"""Return correlated empty plans until released, then forward to the native planner."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

import grpc
import scheduler_pb2 as pb
from scheduler_pb2_grpc import SchedulerServicer, SchedulerStub, add_SchedulerServicer_to_server


class Planner(SchedulerServicer):
    def __init__(self, directory, stub, machine):
        self.directory = directory
        self.stub = stub
        self.machine = machine

    def Plan(self, request, context):
        if not (self.directory / "allow-plan").exists():
            reply = pb.PlanReply(snapshot_id=request.snapshot_id, selected=pb.SelectionBatch())
            if request.requests.entries:
                item, = request.requests.entries
                offer, = item.alternatives.entries
                assert item.kind == pb.REALIZATION and offer.machine == self.machine
                with (self.directory / "empty-plans").open("a") as log:
                    print(item.id, context.peer().rsplit(":", 1)[0], file=log)
            return reply
        if request.requests.entries:
            with (self.directory / "submitted").open("a") as log:
                for item in request.requests.entries:
                    print(item.id, file=log)
        reply = self.stub.Plan(request, timeout=5)
        for selection in reply.selected.entries:
            assert selection.machine == self.machine
            with (self.directory / "selected").open("a") as log:
                print(selection.request_id, file=log)
        return reply


if __name__ == "__main__":
    directory, address, *options = sys.argv[1:]
    endpoint, machine = options or ("127.0.0.1:20080", "managed")
    server = grpc.server(ThreadPoolExecutor(max_workers=4))
    with grpc.insecure_channel(endpoint) as native:
        add_SchedulerServicer_to_server(Planner(Path(directory), SchedulerStub(native), machine), server)
        assert server.add_insecure_port(address) > 0
        server.start()
        server.wait_for_termination()
