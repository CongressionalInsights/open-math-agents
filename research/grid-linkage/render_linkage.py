"""Mark membership and a three-grid counterexample, using exact controls."""
from itertools import product
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from controls import cubic_panel,window,marks,orient

p=cubic_panel()
grids=[window(p,i,j) for i,j in ((0,0),(1,0),(0,1))]
family=[marks(g) for g in grids]
assert all(len(family[i]&family[j])==7 for i,j in ((0,1),(1,2),(0,2)))
plt.rcParams.update({'font.family':'DejaVu Sans','axes.spines.top':False,'axes.spines.right':False,
                     'pdf.fonttype':42})
fig=plt.figure(figsize=(12,5.5),facecolor='white')
fig.text(.04,.95,'When three grid pencils share a cubic',size=20,weight='bold',color='#162c40',va='top')
def label(x,title,body):
    fig.text(x,.82,title,weight='bold',fontsize=13.5,color='#162c40')
    fig.text(x,.755,body,fontsize=9,color='#445968')
label(.04,'A mark distinguishes the third grid','Filled symbols are original marks in the indicated grid.')
label(.54,'Three pairwise links can disagree','All 18 colored segments are designated carriers in this control.')
ax=fig.add_axes([.097,.285,.356,.335])
palette=('#24568b','#008277','#bb6320')
values = [16,17,18,19,32,33,34,35,-49,-50,-51,-52]
for row,S in enumerate(family):
    for col,t in enumerate(values):
        include=(t,t**3) in S
        ax.scatter(col,2-row,s=64 if include else 13,
                   marker=('o','s','^')[col//4] if include else 'o',
                   color=palette[col//4] if include else '#d1d6da')
ax.set(xlim=(-.65,11.65),ylim=(-.6,2.6),xticks=range(12),xticklabels=values,
       yticks=(0,1,2),yticklabels=('Grid 3','Grid 2','Grid 1'))
ax.tick_params(length=0,labelsize=8)
for spine in ax.spines.values():spine.set_visible(False)
for i,name in enumerate(('A','C','B')):
    ax.text(1.5+4*i,2.72,'Role '+name,ha='center',color=palette[i],fontsize=9,weight='bold')
for z in (3.5,7.5):ax.axvline(z,color='#d4dcdf',lw=.7)
# C32 belongs to G1,G2 but not G3.
ax.scatter([4,4],[2,1],s=158,facecolors='none',edgecolors='#25384c',linewidths=1.15)
ax.set_xlabel('Parameter t of the original mark (t, t³)',labelpad=10,fontsize=9)
ax=fig.add_axes([.63,.221,.255,.485])
colors=('#325689','#8e4267','#258575')
levels={-120:(-8,3,5),0:(-7,0,7),120:(-5,-3,8)}
for z,(a,b) in enumerate(((-120,-120),(0,120),(120,0))):
    xs,ys=levels[a],levels[b]
    for x in xs:ax.plot([x,x],[min(ys),max(ys)],c=colors[z],lw=1.15)
    for y in ys:ax.plot([min(xs),max(xs)],[y,y],c=colors[z],lw=1.15)
    for i,j in product(range(3),repeat=2):
        ax.scatter(xs[i],ys[j],marker=('o','s','^')[(i+j)%3],s=28,c=colors[z],
                   edgecolors='white',linewidths=.3,zorder=4)
ax.set(aspect='equal',xlim=(-9,9),ylim=(-9,9),xticks=(-8,-4,0,4,8),yticks=(-8,-4,0,4,8))
ax.tick_params(labelsize=8,length=3)
for spine in ax.spines.values():spine.set_color('#bac4ca')
fig.text(.04,.105,'Each pair shares seven marks. The circled C₃₂ lies in grids 1 and 2\nand is absent from grid 3. Their three pencils meet at y = x³.',
         fontsize=9,color='#334c60',linespacing=1.5)
fig.text(.54,.105,'Colors distinguish the grids. Each pair has a unique smooth cubic.\nThe 27 marks together have cubic evaluation rank ten.',
         fontsize=9,color='#334c60',linespacing=1.5)
out=Path(__file__).resolve().parent
for fmt in ('png','pdf'):
    fig.savefig(out/f'grid-linkage.{fmt}',dpi=145,metadata={'Title':'When three grid pencils share a cubic'})
