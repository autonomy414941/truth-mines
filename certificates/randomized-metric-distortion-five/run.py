"""Regenerate the proof in a pipe, with small corruptions for negative controls."""

import struct
import subprocess
import sys


def main(search, verify, mode):
    with subprocess.Popen([search], stdout=subprocess.PIPE) as producer:
        stream = producer.stdout
        if mode == "full":
            with stream:
                checked = subprocess.run([verify], stdin=stream, check=False)
            status = producer.wait()
            if checked.returncode or status:
                sys.exit(f"search exited {status}, verification exited {checked.returncode}")
            return

        with stream:
            prefix = bytearray(stream.read(4096))
        producer.wait()
        if prefix[:6] != bytes([0, 1, 2, 3, 65, 0]):
            sys.exit("unexpected initial support")
        root = 8 + 20 * int.from_bytes(prefix[6:8], "little")
        if root + 4 >= len(prefix) or not prefix[root]:
            sys.exit("expected a split at the root")
        if mode == "wrong-winner":
            # A pure ballot 01234 now elects its last choice.
            struct.pack_into("<5I", prefix, 8, 0, 0, 0, 0, 1)
        elif mode == "premature-leaf":
            prefix[root] = 0
        elif mode == "reused-id":
            struct.pack_into("<H", prefix, root + 1, 0)
        elif mode == "missing-child":
            del prefix[root + 3:]
        else:
            sys.exit("unknown mode")
        sys.exit(subprocess.run([verify], input=prefix, check=False).returncode)


if __name__ == "__main__":
    main(*sys.argv[1:])
