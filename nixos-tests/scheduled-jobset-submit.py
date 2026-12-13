def curl(name, *args):
    return shlex.join([tools["curl"], "-fsS", "--max-time", "10", f"{origin}/jobset/demo/{name}", *args])


def submit(name, token=None):
    url = f"{origin}/jobset/demo/{name}"
    if token is None:
        page = controller.succeed(curl(name, "-H", "Accept: text/html"))
        field = re.search(r'name="triggerId"\s+value="([0-9a-f-]{36})"', page)
        assert field is not None and "Evaluate jobset" in page, page
        token = field[1]
    post = curl(name, "-H", "Accept: text/html", "-H", f"Origin: {origin}", "--referer", url,
                "--data-urlencode", f"triggerId={token}", "-o", "/dev/null", "-w", "%{http_code} %{redirect_url}")
    assert controller.succeed(post).strip() == f"303 {url}"
    return token
