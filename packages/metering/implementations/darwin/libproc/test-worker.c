#include <inttypes.h>
#include <libproc.h>
#include <stdio.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>

int main(void) {
    alarm(30);
    struct rusage_info_v0 usage = {0};
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V0, (rusage_info_t *)&usage) != 0) return 1;
    printf("%" PRIu64 "\n", usage.ri_proc_start_abstime);
    if (fflush(stdout) || getchar() != 'g') return 1;

    // Burn a known amount of process CPU and remain alive for the next read.
    uint64_t start = clock_gettime_nsec_np(CLOCK_PROCESS_CPUTIME_ID);
    while (clock_gettime_nsec_np(CLOCK_PROCESS_CPUTIME_ID) - start < 100000000) {}
    puts("done");
    if (fflush(stdout) || getchar() != 'q') return 1;
    return 0;
}
