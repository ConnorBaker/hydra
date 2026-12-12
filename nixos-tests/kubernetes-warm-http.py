"""Test-only static cache. Record completed body writes, including errors."""
import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import itertools
import json
import threading


class Body:
    def __init__(self, stream):
        self.stream = stream
        self.size = 0
        self.flushed = False

    def write(self, data):
        written = self.stream.write(data)
        if written != len(data):
            raise OSError("short response write")
        self.size += written
        return written

    def flush(self):
        self.stream.flush()
        self.flushed = True


class Handler(SimpleHTTPRequestHandler):
    def parse_request(self):
        if not super().parse_request():
            return False
        self.number = self.server.begin(self.client_address[0], self.command, self.path)
        return True

    def send_response(self, code, message=None):
        if self.number is None:  # Rejected before a complete request, e.g. an overlong line.
            self.server.record("invalid")
        self.status, self.length = int(code), None
        super().send_response(code, message)

    def send_header(self, keyword, value):
        if keyword.lower() == "content-length":
            self.length = int(value)
        super().send_header(keyword, value)

    def end_headers(self):
        super().end_headers()
        self.wfile = Body(self.wfile)

    def handle_one_request(self):
        self.number = None
        stream = self.wfile
        try:
            super().handle_one_request()
            if self.number is None:  # Includes port checks with no HTTP request.
                return
            body = self.wfile
            expected = 0 if self.command == "HEAD" or self.status == 304 else self.length
            if isinstance(body, Body) and body.flushed and body.size == expected:
                self.server.record("end", self.number, self.status, body.size)
            else:
                self.server.record("incomplete", self.number)
        finally:
            self.wfile = stream


class Cache(ThreadingHTTPServer):
    def __init__(self, address, directory, log):
        super().__init__(address, partial(Handler, directory=directory))
        self.lock = threading.Lock()
        self.numbers = itertools.count()
        self.log = log

    def begin(self, address, method, path):
        with self.lock:
            number = next(self.numbers)
            print(json.dumps(["begin", number, address, method, path]), file=self.log, flush=True)
            return number

    def record(self, *row):
        with self.lock:
            print(json.dumps(row), file=self.log, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("port", type=int)
    parser.add_argument("--bind", required=True)
    parser.add_argument("--directory", required=True)
    parser.add_argument("--log", required=True)
    args = parser.parse_args()
    with open(args.log, "x") as output, Cache((args.bind, args.port), args.directory, output) as server:
        server.serve_forever()
