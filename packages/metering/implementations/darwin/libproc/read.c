#include <errno.h>
#include <inttypes.h>
#include <libproc.h>
#include <mach/mach_time.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    char *end;
    errno = 0;
    long pid = strtol(argv[1], &end, 10);
    if (errno || *end || pid <= 0 || pid > INT32_MAX) return 1;

    mach_timebase_info_data_t base;
    struct rusage_info_v0 usage = {0};
    if (mach_timebase_info(&base) != KERN_SUCCESS ||
        proc_pid_rusage((pid_t)pid, RUSAGE_INFO_V0, (rusage_info_t *)&usage) != 0 ||
        usage.ri_proc_exit_abstime != 0) return 1;

    uint64_t observed = mach_absolute_time();
    return printf("%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %u %u\n",
                  usage.ri_proc_start_abstime, observed, usage.ri_user_time,
                  usage.ri_system_time, usage.ri_phys_footprint, base.numer, base.denom) < 0;
}
