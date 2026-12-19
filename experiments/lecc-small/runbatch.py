#!/usr/bin/env python3
"""Run classes_top.py on every graph6 line of a file, in parallel, one log per graph."""
import sys, subprocess, hashlib, os
from concurrent.futures import ThreadPoolExecutor
src, outdir, jobs = sys.argv[1], sys.argv[2], int(sys.argv[3])
here = os.path.dirname(os.path.abspath(__file__))
graphs = [l.strip() for l in open(src) if l.strip()]
def run(g):
    name = hashlib.md5(g.encode()).hexdigest()[:8]
    with open(os.path.join(outdir, name + '.txt'), 'w') as fh:
        fh.write('graph %s\n' % g); fh.flush()
        subprocess.run(['timeout', os.environ.get('RUN_TIMEOUT', '5400'), sys.executable, '-u', os.path.join(here, 'classes_top.py'), g],
                       stdout=fh, stderr=subprocess.STDOUT)
with ThreadPoolExecutor(jobs) as ex:
    list(ex.map(run, graphs))
