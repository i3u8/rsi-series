import re,os,sys,shutil
B='/workspace/rsi-series/2026-12-11'
slug='self-improving-agents-improve-at-improving'
for lang,d in [('cn','blog-cn'),('en','blog-en'),('ja','blog-ja')]:
    s=open(f'{B}/drafts/{lang}.md').read()
    for k in ['swap','arms','rounds']:
        svg=open(f'{B}/svg/{k}-{lang}.svg').read().strip()
        svg=re.sub(r'<\?xml[^>]*\?>\s*','',svg)
        svg=' '.join(l.strip() for l in svg.splitlines())  # single line keeps markdown from breaking
        s=s.replace(f'%%SVG_{k.upper()}%%',svg)
    rp=f'{B}/drafts/rerun-{lang}.txt'
    if os.path.exists(rp): s=s.replace('%%RERUN%%',open(rp).read().strip())
    assert '%%' not in s or 'nofinal' in sys.argv, (lang, re.findall(r'%%\w+%%',s))
    open(f'{B}/final/{lang}.md','w').write(s)
    if len(sys.argv)>1 and sys.argv[1] not in ('nofinal',):
        dst=f'{sys.argv[1]}/src/content/{d}/{slug}.md'; shutil.copy(f'{B}/final/{lang}.md',dst); print('->',dst)
if len(sys.argv)>1 and sys.argv[1]!='nofinal':
    a=f'{sys.argv[1]}/public/assets/{slug}'; os.makedirs(a,exist_ok=True)
    for f in os.listdir(f'{B}/webp'): shutil.copy(f'{B}/webp/{f}',a)
    print(sorted(os.listdir(a)))
