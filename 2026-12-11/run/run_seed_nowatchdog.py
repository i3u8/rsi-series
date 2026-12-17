"""Run seed_run.py unchanged, with only the 10-minute faulthandler traceback dump disabled
(on this machine the dump segfaulted the process mid-life). Frozen files are not modified."""
import faulthandler, os, runpy, sys
sys.path.insert(0, os.getcwd())
faulthandler.dump_traceback_later = lambda *a, **k: None
sys.argv = ['seed_run.py'] + sys.argv[1:]
runpy.run_path('seed_run.py', run_name='__main__')
