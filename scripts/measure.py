"""Sample only the process tree of this run, with kernel-specific timings."""
import argparse
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def processes(root):
    todo = [root]
    seen = set()
    while todo:
        pid = todo.pop()
        if pid in seen:
            continue
        seen.add(pid)
        p = Path("/proc", str(pid))
        try:
            info = {}
            for line in (p / "status").read_text().splitlines():
                key, _, data = line.partition(":")
                if key in ("Name", "VmRSS"):
                    info[key] = data.strip()
            for task in (p / "task").iterdir():
                try:
                    todo.extend(map(int, (task / "children").read_text().split()))
                except (FileNotFoundError, ProcessLookupError, PermissionError):
                    pass
            yield info.get("Name", ""), int(info.get("VmRSS", "0").split()[0])
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            pass


def run(label, command):
    start = time.monotonic()
    proc = subprocess.Popen(command)
    total = peak_lean = samples = 0
    kernels = {}
    while proc.poll() is None:
        now = time.monotonic()
        procs = list(processes(proc.pid))
        samples += 1
        total = max(total, sum(mem for _, mem in procs))
        peak_lean = max(peak_lean, sum(1 for name, _ in procs if name == "lean"))
        for name, mem in procs:
            if name in {"con-ron", "leanchecker", "leanexport"}:
                t0, _, peak, n = kernels.get(name, (now, now, 0, 0))
                kernels[name] = (t0, now, max(peak, mem), n+1)
        try:
            proc.wait(timeout=1)
        except subprocess.TimeoutExpired:
            pass
    largest = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"{label} status={proc.returncode} seconds={time.monotonic()-start:.2f} "
          f"largest_child_maxrss_KiB={largest} sampled_tree_rss_KiB={total} "
          f"sampled_simultaneous_lean={peak_lean} samples={samples}", flush=True)
    for kernel, (t0, t1, peak, n) in sorted(kernels.items()):
        print(f"{kernel} first_to_last_s={t1-t0:.2f} sampled_rss_KiB={peak} samples={n}", flush=True)
    return proc.returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    sys.exit(run(args.label, args.command))
