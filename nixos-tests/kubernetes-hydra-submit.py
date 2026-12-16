browser = lane["browser"]
token = browser.form()
browser.reject_foreign_origin(token)
assert web.query(lane, "SELECT count(*) FROM hydra_jobset_run_registry.runs") == "0"
browser.submit(token)
lane["token"] = token
guest = servers[lane["node"]]
output = lane["realization"]["outputPath"]
guest.wait_until_succeeds(f"test -s {settings['state']}/descendant && test -f {quote(output)}", timeout=timeout)
lane["early"] = check_early(lane)
