#include <inttypes.h>
#include <libproc.h>
#include <mach/mach_time.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static void burn(void) {
    uint64_t start = clock_gettime_nsec_np(CLOCK_PROCESS_CPUTIME_ID);
    while (clock_gettime_nsec_np(CLOCK_PROCESS_CPUTIME_ID) - start < 100000000) {}
}

static uint64_t usec(struct timeval t) {
    return (uint64_t)t.tv_sec * 1000000 + (uint64_t)t.tv_usec;
}

// The worker is the sole parent of this one descendant. Publish its identity
// before the interval and reap it before the worker's second observation.
static int departed(void) {
    int gate[2];
    if (pipe(gate)) return 1;
    pid_t pid = fork();
    if (pid < 0) return 1;
    if (!pid) {
        alarm(30);
        close(gate[1]);
        char command;
        if (read(gate[0], &command, 1) != 1 || command != 'd') _exit(1);
        burn();
        _exit(0);
    }
    close(gate[0]);
    struct rusage_info_v0 usage = {0};
    if (proc_pid_rusage(pid, RUSAGE_INFO_V0, (rusage_info_t *)&usage) != 0) return 1;
    printf("%d %" PRIu64 "\n", (int)pid, usage.ri_proc_start_abstime);
    if (fflush(stdout) || getchar() != 'd' || write(gate[1], "d", 1) != 1) return 1;
    close(gate[1]);
    struct rusage terminal;
    int status;
    if (wait4(pid, &status, 0, &terminal) != pid || !WIFEXITED(status) || WEXITSTATUS(status)) return 1;
    // This terminal total only witnesses work by the departed process.
    printf("%" PRIu64 "\n", usec(terminal.ru_utime) + usec(terminal.ru_stime));
    return fflush(stdout);
}

int main(void) {
    alarm(30);
    struct rusage_info_v0 usage = {0};
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V0, (rusage_info_t *)&usage) != 0) return 1;
    mach_timebase_info_data_t base;
    if (mach_timebase_info(&base) != KERN_SUCCESS) return 1;
    printf("%" PRIu64 " %u %u\n", usage.ri_proc_start_abstime, base.numer, base.denom);
    if (fflush(stdout) || getchar() != 'g') return 1;
    burn();
    puts("done");
    if (fflush(stdout) || getchar() != 'f' || departed() || getchar() != 'q') return 1;
    return 0;
}
