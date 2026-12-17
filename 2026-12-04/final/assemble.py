import re,sys
D='/workspace/rsi-series/2026-12-04'
def svg(n): return open(f'{D}/svg/{n}.svg').read().strip()
out={}
for lang in ['cn','en','ja']:
    if lang=='cn':
        t=open(f'{D}/final/cn.stage.md').read()
    else:
        draft=open(f'{D}/drafts/{lang}.md').read().split('\n')
        body=open(f'{D}/final/{lang}.body').read()
        body=re.sub(r'\{\{L(\d+)\}\}',lambda m:draft[int(m.group(1))-1],body)
        t=open(f'{D}/final/{lang}.head').read()+'\n'+body.rstrip('\n')+'\n\n'+open(f'{D}/final/{lang}.tail').read()
    U=lang.upper()
    t=t.replace(f'@@SVG_BUDGET_{U}@@',svg(f'budget-{lang}')).replace(f'@@SVG_GATES_{U}@@',svg(f'gates-{lang}'))
    t=t.replace('@@TSP_PARAGRAPH@@',open(f'{D}/final/{lang}.tsp').read().strip())
    t=t.replace('@@PFSP_PARAGRAPH@@',open(f'{D}/final/{lang}.pfsp').read().strip())
    t=t.replace('@@FOOTNOTES@@',open(f'{D}/final/{lang}.fn').read().strip())
    assert '@@' not in t, re.findall(r'@@\w+@@',t)
    assert '{{L' not in t
    t=re.sub(r'\n{3,}','\n\n',t)
    open(f'{D}/final/{lang}.md','w').write(t)
    # counts
    b=t.split('---',2)[2]
    b=re.split(r'\n## (参考来源|Sources|参考文献)\n',b)[0]
    b=re.sub(r'<figure.*?</figure>','',b,flags=re.S)
    b=re.sub(r'\[!\[[^\]]*\]\([^)]*\)\]\([^)]*\)','',b)
    b=re.sub(r'\]\([^)]*\)',']',b)
    print(lang,'han',len(re.findall(r'[\u4e00-\u9fff]',b)),'en-words',len(re.findall(r"[A-Za-z0-9][A-Za-z0-9'.\-]*",b)),'ja-chars',len(re.findall(r'[\u3040-\u30ff\u4e00-\u9fff]',b)))
