#!/usr/bin/env python3
"""The state in which the program is started, compared with what the compiler's theorem asks for
(docs/SOUNDNESS.md, N2): stops build/nm at cake_main and reads the registers and the first words of the heap.

usage: heap_words.py build/nm          (Linux, x86-64; needs nm from binutils)"""
import ctypes, os, signal, struct, subprocess, sys, tempfile

HEAP, STACK = 1073737728, 335007449088          # Loaded.lo, Loaded.hi in ConPanqueque/Lift/Checker/MachThm.lean
WORDS = ["cake_bitmaps", "cake_bitmaps_buffer_begin", "cake_bitmaps_buffer_end",
         "cake_codebuffer_begin", "cake_codebuffer_end"]
TRACEME, CONT, GETREGS = 0, 7, 12

libc = ctypes.CDLL(None, use_errno=True)
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
libc.ptrace.restype = ctypes.c_long


def ptrace(request, pid, data=None):
    if libc.ptrace(request, pid, None, data) == -1:
        sys.exit(f"ptrace: {os.strerror(ctypes.get_errno())}")


def symbols(exe):
    lines = subprocess.run(["nm", exe], check=True, capture_output=True, text=True).stdout.splitlines()
    return {f[2]: int(f[0], 16) for f in map(str.split, lines) if len(f) == 3}


def start(exe, arg, entry):
    """The registers rdi, rsi, rdx, rcx at the entry and the first five words of the heap."""
    pid = os.fork()
    if pid == 0:
        libc.ptrace(TRACEME, 0, None, None)
        os.execv(exe, [exe, arg])
    try:
        while True:
            _, status = os.waitpid(pid, 0)
            if not os.WIFSTOPPED(status):
                pid = None
                sys.exit("the program ended before cake_main")
            sig = os.WSTOPSIG(status)
            if sig == signal.SIGTRAP:
                regs = ctypes.create_string_buffer(27 * 8)
                ptrace(GETREGS, pid, regs)
                r = struct.unpack("27Q", regs.raw)   # struct user_regs_struct
                with open(f"/proc/{pid}/mem", "r+b", buffering=0) as mem:
                    if r[16] == entry + 1:
                        mem.seek(r[13])
                        return (r[14], r[13], r[12], r[11]), struct.unpack("5Q", mem.read(40))
                    mem.seek(entry)                  # after an exec (the runtime may start itself again): a breakpoint
                    mem.write(b"\xcc")
                sig = 0
            ptrace(CONT, pid, sig)
    finally:
        if pid:
            os.kill(pid, signal.SIGKILL)
            os.waitpid(pid, 0)


def main():
    exe = os.path.abspath(sys.argv[1])
    sym = symbols(exe)
    with tempfile.NamedTemporaryFile("w", suffix=".ndjson") as f:
        f.write('{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},'
                '"lean":{"githash":"","version":"4.0.0"}}}\n')
        f.flush()
        (rdi, rsi, rdx, rcx), words = start(exe, f.name, sym["cake_main"])
    checks = [("entry", rdi, sym["cake_main"]), ("heap", rsi, HEAP), ("stack", rdx, STACK)]
    checks += [(f"heap word {i} ({name})", words[i], sym[name]) for i, name in enumerate(WORDS)]
    wrong = [f"{what}: {got:#x}, not {want:#x}" for what, got, want in checks if got != want]
    if rcx < STACK + 2040:
        wrong.append(f"end of the stack: {rcx:#x}, less than 2040 bytes")
    if sym["cake_bitmaps"] % 8:
        wrong.append("cake_bitmaps is not aligned")
    print("\n".join(wrong + [f"start of the program: {len(wrong)} wrong"]))
    sys.exit(bool(wrong))


main()
