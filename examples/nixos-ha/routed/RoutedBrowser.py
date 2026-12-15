"""A rendered jobset form retained across a routed PostgreSQL handoff."""

from html import unescape
from http.client import HTTPResponse
from http.cookies import SimpleCookie
import json
import re
import socket
from urllib.parse import urljoin, urlsplit
from urllib.request import Request, urlopen


class Form:
    def __init__(self, origin, project, jobset, until):
        self.url = f"{origin}/jobset/{project}/{jobset}"
        address = urlsplit(self.url)
        self.endpoint = (address.hostname, address.port)
        page = until(self.page, f"the {jobset} evaluation form")
        form = re.search(r'<form method="post"\s+action="([^"]+)">\s*'
                         r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', page)
        assert form and urljoin(self.url, unescape(form[1])) == self.url, page
        self.trigger = {"force": False, "triggerId": form[2]}
        body = f"triggerId={form[2]}".encode()
        self.request = (
            f"POST {address.path} HTTP/1.1\r\nHost: {address.netloc}\r\n"
            f"Origin: {origin}\r\nReferer: {self.url}\r\nAccept: text/html\r\n"
            "Content-Type: application/x-www-form-urlencoded\r\n"
            f"Content-Length: {len(body)}\r\nConnection: close\r\n\r\n"
        ).encode() + body

    def page(self, cookie=""):
        request = Request(self.url, headers={"Accept": "text/html", "Cookie": cookie})
        with urlopen(request, timeout=10) as response:
            assert response.url == self.url
            return response.read().decode()

    def unavailable(self):
        # The original gateway is gone. An unrelated listener must not answer for it.
        with socket.create_connection(self.endpoint, timeout=12) as connection:
            connection.sendall(self.request)
            with HTTPResponse(connection) as response:
                response.begin()
                assert response.status == 502, response.status
                response.read()

    def submit(self, *, replay):
        with socket.create_connection(self.endpoint, timeout=12) as connection:
            connection.sendall(self.request)
            with HTTPResponse(connection) as response:
                response.begin()
                assert response.status == 303 and response.getheader("Location") == self.url, response.status
                cookies = SimpleCookie()
                for value in response.headers.get_all("Set-Cookie", []):
                    cookies.load(value)
                response.read()
        assert cookies
        page = self.page("; ".join(f"{key}={item.coded_value}" for key, item in cookies.items()))
        message = "This request was already registered" if replay else "Evaluation request registered"
        match = re.search(rf"{message} as run ([0-9]+)\.", page)
        assert match, page
        return int(match[1])

    def completed(self, invocation, profile):
        with urlopen(Request(self.url, headers={"Accept": "application/json"}), timeout=10) as response:
            run = json.load(response)["latest"]
        assert run["id"] == int(invocation) and run["status"] == "succeeded", run
        assert run["evaluation"]["status"] == "succeeded", run
        build, = run["builds"]
        assert build["status"] == "succeeded" and build["worker"] == "managed", build
        assert build["derivationPath"] == profile["derivationPath"]
        assert build["outputPath"] == profile["outputPath"]
