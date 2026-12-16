# Share the frontend's exposed paths with the isolated ingress check.
port: {
  "/".return = "404";
  "/api/v1/jobsets".proxyPass = "http://127.0.0.1:${toString port}";
}
