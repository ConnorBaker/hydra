// One Linux subreaper per local, nondelegating build. The executor only
// sees the trusted helper's report after every descendant has exited.
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <unistd.h>

static void fail(const char *operation) {
    perror(operation);
    _exit(125);
}

static int join(pid_t helper) {
    int result = 125;
    for (;;) {
        int status;
        pid_t child = waitpid(-1, &status, __WALL);
        if (child < 0) {
            if (errno == EINTR) continue;
            if (errno == ECHILD) return result;
            fail("waitpid");
        }
        // Once reaped, this PID can be reused by a later descendant.
        if (child == helper && (WIFEXITED(status) || WIFSIGNALED(status))) {
            helper = -1;
            if (WIFEXITED(status)) result = WEXITSTATUS(status);
        }
    }
}

int main(int argc, char **argv) {
    int probe = argc == 2 && !strcmp(argv[1], "check");
    if (!probe && (argc < 3 || strcmp(argv[1], "join") || argv[2][0] != '/'))
        return 125;

    struct sigaction reset = {.sa_handler = SIG_DFL};
    if (sigemptyset(&reset.sa_mask) || sigaction(SIGCHLD, &reset, NULL))
        fail("SIGCHLD");
    if (prctl(PR_SET_CHILD_SUBREAPER, 1L, 0L, 0L, 0L))
        fail("PR_SET_CHILD_SUBREAPER");
    if (prctl(PR_SET_NO_NEW_PRIVS, 1L, 0L, 0L, 0L))
        fail("PR_SET_NO_NEW_PRIVS");

    int report = memfd_create("hydra-build-report", MFD_CLOEXEC);
    if (report < 0) fail("memfd_create");
    pid_t helper = fork();
    if (helper < 0) fail("fork");
    if (!helper) {
        if (dup2(report, STDOUT_FILENO) < 0 || close_range(3, ~0U, 0))
            fail("prepare helper descriptors");
        if (probe) _exit(0);
        char *const env[] = {NULL};
        execve(argv[2], argv + 2, env);
        fail("execve");
    }
    int status = join(helper);
    if (status) return status;
    if (probe) return puts("local-descendants-v1") < 0;
    if (lseek(report, 0, SEEK_SET) < 0) fail("rewind report");
    char buffer[8192];
    for (;;) {
        ssize_t n = read(report, buffer, sizeof buffer);
        if (n == 0) return fflush(stdout) != 0;
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) fail("read report");
        if (fwrite(buffer, 1, n, stdout) != (size_t)n) fail("write report");
    }
}
