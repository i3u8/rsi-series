import sys,re,time,urllib.request,urllib.parse,json
qs=sys.argv[1:]
out={}
for q in qs:
  url="https://export.arxiv.org/api/query?"+urllib.parse.urlencode({"search_query":q,"sortBy":"submittedDate","sortOrder":"descending","max_results":"100"})
  for attempt in range(4):
    try:
      d=urllib.request.urlopen(url,timeout=60).read().decode(); break
    except Exception as ex:
      print("ERR",q,ex,file=sys.stderr); time.sleep(10)
  else: continue
  for e in d.split('<entry>')[1:]:
    i=re.search(r'<id>(.*?)</id>',e).group(1).split('/')[-1]
    p=re.search(r'<published>(.*?)</published>',e).group(1)
    if p<'2026-11-26T16:00': continue
    t=' '.join(re.search(r'<title>(.*?)</title>',e,re.S).group(1).split())
    s=' '.join(re.search(r'<summary>(.*?)</summary>',e,re.S).group(1).split())
    cat=re.search(r'primary_category term="(.*?)"',e).group(1)
    out[i]=dict(p=p,t=t,s=s,cat=cat,q=q)
  time.sleep(4)
json.dump(out,open('hits.json','a'),ensure_ascii=False); open('hits.json','a').write('\n')
for i,v in sorted(out.items(),key=lambda x:x[1]['p']):
  print(i,v['p'][:16],v['cat'],v['t'])
