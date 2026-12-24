# run build_numbers_fs.py one top-level statement at a time; a statement that raises is recorded and skipped
import ast, sys, os, traceback
p = sys.argv[1]
src = open(p).read()
tree = ast.parse(src)
ns = {'__file__': os.path.abspath(p), '__name__': '__main__'}
errs = []
for node in tree.body:
    mod = ast.Module(body=[node], type_ignores=[])
    try:
        exec(compile(mod, p, 'exec'), ns)
    except SystemExit:
        pass
    except Exception as e:
        errs.append('line %d: %s: %s' % (node.lineno, type(e).__name__, str(e)[:120]))
import json
d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(p)), 'macros_out.json')))
d['statement_errors'] = errs
json.dump(d, open(os.path.join(os.path.dirname(os.path.abspath(p)), 'macros_out.json'), 'w'), indent=1)
print('statement errors', len(errs)); print('\n'.join(errs[:20]))
