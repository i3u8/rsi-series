"""In-cage forwarder: 127.0.0.1:<port> -> unix socket (the host allowlist proxy), then
exec argv. ``python3 -I cage_fwd.py <sock> <port> -- argv...``. Stdlib only.

The listener runs in a forked, detached child with stdio closed (so it never holds
the agent's stdout pipe); it dies with the cage's pid namespace."""

import os
import socket
import sys
import threading


def pump(a, b):
    try:
        while True:
            d = a.recv(65536)
            if not d:
                break
            b.sendall(d)
    except OSError:
        pass
    finally:
        try:
            b.shutdown(socket.SHUT_WR)
        except OSError:
            pass


def serve(lst, path):
    while True:
        try:
            c, _ = lst.accept()
        except OSError:
            return
        try:
            u = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            u.connect(path)
        except OSError:
            c.close()
            continue
        threading.Thread(target=pump, args=(c, u), daemon=True).start()
        threading.Thread(target=pump, args=(u, c), daemon=True).start()


def main(argv):
    if len(argv) < 5 or argv[3] != "--":
        sys.stderr.write("usage: cage_fwd.py <sock> <port> -- argv...\n")
        return 64
    path, port, cmd = argv[1], int(argv[2]), argv[4:]
    lst = socket.socket()
    lst.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    lst.bind(("127.0.0.1", port))
    lst.listen(64)
    if os.fork() == 0:
        os.setsid()
        devnull = os.open(os.devnull, os.O_RDWR)
        for fd in (0, 1, 2):
            os.dup2(devnull, fd)
        serve(lst, path)
        os._exit(0)
    lst.close()
    os.execvp(cmd[0], cmd)
    return 127


if __name__ == "__main__":
    sys.exit(main(sys.argv))
