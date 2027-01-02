// Linux. Fork from a small process so that Python's RSS is not charged to emit.
#include <stdio.h>
#include <time.h>
#include <sys/wait.h>
#include <sys/resource.h>
#include <unistd.h>

static double milliseconds(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000.0 + t.tv_nsec / 1e6;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    struct rusage usage;
    int status;
    double start = milliseconds();
    pid_t child = fork();
    if (child < 0) return 3;
    if (child == 0) {
        execvp(argv[1], argv + 1);
        perror("execvp");
        _exit(127);
    }
    if (wait4(child, &status, 0, &usage) < 0) return 4;
    double elapsed = milliseconds() - start;
    if (!WIFEXITED(status) || WEXITSTATUS(status)) return 5;
    FILE *out = fopen("metrics", "w");
    if (!out) return 6;
    fprintf(out, "%.6f %.6f\n", elapsed, usage.ru_maxrss / 1024.0);
    return fclose(out) != 0;
}
