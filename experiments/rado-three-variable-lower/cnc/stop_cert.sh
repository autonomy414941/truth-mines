#!/bin/sh
# stop_cert.sh: stop a certify.py run on this machine; verified leaves stay in the output file and a restart resumes.
# It matches only certify.py and the solver and checker processes that read its own files /dev/shm/cert_<pid>.*,
# so other jobs on a shared machine that use the same solver are left alone.
# Run it as "sh stop_cert.sh" with nothing else on the command line: the patterns must not match the caller.
pkill -f "certif[y][.]py"; sleep 1; pkill -f "shm/cert_[0-9]"; sleep 1; rm -f /dev/shm/cert_[0-9]*.cnf /dev/shm/cert_[0-9]*.lrat; pgrep -f -c "certif[y][.]py"
