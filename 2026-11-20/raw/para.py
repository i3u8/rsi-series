import re,html,sys
t=open(sys.argv[1],encoding='utf-8').read()
t=re.sub(r'<math.*?alttext="([^"]*)".*?</math>',lambda m:' '+html.unescape(m.group(1))+' ',t,flags=re.S)
out=[]
for m in re.finditer(r'<(h[1-6]|p|figcaption|caption)[^>]*>(.*?)</\1>',t,flags=re.S):
    s=re.sub(r'\s+',' ',html.unescape(re.sub(r'<[^>]+>','',m.group(2)))).strip()
    if s: out.append(('## ' if m.group(1).startswith('h') else '')+s)
open(sys.argv[2],'w').write('\n'.join(out)); print(len(out))
