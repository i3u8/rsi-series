"""Shared foundation of the vendored benchmark adapters (see ``pdrl_bench/PROVENANCE.md``).

The AnalogCoder, SGAnalog, CVDP, VerilogEval and RTLLM adapters build on:

* ``adapter.ExtBenchmarkAdapter`` -- the interface (load / starter_files / grade / oracle_files);
* ``bare_driver.BareWorkspaceDriver`` -- one caged ``claude -p`` turn per task (the bare arm);
* ``workspace_driver`` -- turn limits, the run record, workspace seed / copy, in-flight watcher;
* ``isolation`` -- the macOS per-task ``sandbox-exec`` cage around the agent CLI ($0 fail-closed
  probe, process reaper, crash-safe manifest; Linux uses ``pdrl_loop.sandbox.linux_cage``);
* ``meter`` -- the in-flight spend meter behind the per-task ceiling;
* ``env`` -- scratch paths (``EXT_BENCH_ROOT``) and the never-write-inside-the-repo guard.

Stdlib only at import.
"""
