"""Measure how many tokens OpenEvolve v0.4.1 puts into one prompt at its default
config, using real PFSP programs from the Agentic-AAD release as the archive.
No model call is made. Token counts use tiktoken o200k_base as a proxy tokenizer."""
import tiktoken, json
from openevolve.config import Config
from openevolve.prompt.sampler import PromptSampler
R='Agentic-AAD/'
files={
 'oe_solver':R+'solvers/pfsp/frameworks/openevolve-deepseek/solver.py',
 'base_ig':R+'baselines/pfsp/ig_pfsp.py',
 'kimi':R+'solvers/pfsp/improve/kimi/v057_k50.py',
 'glm':R+'solvers/pfsp/improve/glm/v038_kick.py',
 'gpt':R+'solvers/pfsp/improve/gpt/v098.py',
 'deepseek':R+'solvers/pfsp/improve/deepseek/v029_double_perturb.py',
 'reevo':R+'solvers/pfsp/frameworks/reevo-deepseek/best_operator.py',
}
code={k:open(v).read() for k,v in files.items()}
enc=tiktoken.get_encoding('o200k_base')
tok=lambda s:len(enc.encode(s))
cfg=Config()
print('defaults: num_top_programs',cfg.prompt.num_top_programs,'num_diverse_programs',cfg.prompt.num_diverse_programs,
      'include_artifacts',cfg.prompt.include_artifacts,'diff_based',cfg.diff_based_evolution)
ps=PromptSampler(cfg.prompt)
order=['oe_solver','base_ig','kimi','glm','gpt','deepseek','reevo']
scores={k:0.9-0.05*i for i,k in enumerate(order)}
progs=[dict(id=k,code=code[k],metrics={'combined_score':scores[k]},metadata={}) for k in order]
art={'stderr':'','stdout':'instance VFR100_20_1 makespan 6245 valid\n'*5}
def build(parent,top,insp):
    p=ps.build_prompt(current_program=parent['code'],parent_program=parent['code'],program_metrics=parent['metrics'],
        previous_programs=top[:cfg.prompt.num_top_programs],top_programs=top,inspirations=insp,language='python',
        evolution_round=10,diff_based_evolution=True,program_artifacts=art)
    return p['system']+'\n'+p['user']
parent=progs[0]
top=progs[1:1+cfg.prompt.num_top_programs+cfg.prompt.num_diverse_programs]
insp=progs[-cfg.prompt.num_diverse_programs:]
full=build(parent,top,insp)
alone=build(parent,[],[])
print('parent program tokens',tok(parent['code']))
print('archive programs in prompt: top/diverse',len(top),'inspirations',len(insp))
print('OpenEvolve default prompt tokens',tok(full))
print('same prompt with no archive programs',tok(alone))
print('share of prompt taken by archive context %.1f%%'%(100*(tok(full)-tok(alone))/tok(full)))
# how many program bodies are actually rendered (count distinct code snippets present)
present=[k for k in order if code[k][:200] in full]
print('program bodies rendered verbatim:',present)
json.dump(dict(full=tok(full),alone=tok(alone),present=present),open('prompt_price.json','w'))
open('prompt_full.txt','w').write(full)
