#!/bin/sh
# stop.sh: stop a cnc.py run on this machine; the log keeps every finished cube and a restart resumes.
# Run it as "sh stop.sh" with nothing else on the command line: the patterns must not match the caller.
pkill -f "cnc[.]py"; sleep 1; pkill -f "shm/cnc_[0-9]"; sleep 1; rm -f /dev/shm/cnc_*.cnf; pgrep -f -c "cnc[.]py"
