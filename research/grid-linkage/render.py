"""Draw the original selected carriers using affine axes and explicit copy offsets."""
from pathlib import Path
from itertools import product
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.lines import Line2D
from controls import cubic_panel, conflict_panel, cusp, window, orient, line

OUT = Path(__file__).resolve().parent
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.spines.top':False,
                     'axes.spines.right':False,'pdf.fonttype':42,'axes.labelcolor':'#374151',
                     'axes.edgecolor':'#bdc7cf','xtick.color':'#536271','ytick.color':'#536271'})
navy,teal,amber = '#24568b','#008277','#bb6320'
ink,muted,light = '#162c40','#445968','#ccd9dd'
roles = [('A',navy,'o'),('C',teal,'s'),('B',amber,'^')]
base = conflict_panel()
panel = cubic_panel()
all_edges = list(panel.values())
assert all(orient(*e)==0 for e in base+all_edges)
assert len({line(e[0],e[1]) for e in all_edges})==256

def draw(ax, es, transform, color, width, alpha=1, zorder=1, style='solid'):
    segments = []
    for edge in es:
        xy = sorted(transform(p) for p in edge)
        segments.append((xy[0],xy[-1]))
    ax.add_collection(LineCollection(segments,colors=color,linewidths=width,
                                    alpha=alpha,zorder=zorder,linestyles=style))
    ax.autoscale_view()

def points(ax,es,transform,size):
    for i,(_,color,shape) in enumerate(roles):
        xy = [transform(p) for p in sorted({e[i] for e in es})]
        ax.scatter(*zip(*xy),s=size,marker=shape,c=color,edgecolors='white',
                   linewidths=.32,zorder=4)

def basic(ax):
    ax.tick_params(length=3,labelsize=8)
    ax.grid(alpha=.25,color='#b4c3cc',linewidth=.5,zorder=0)

def heading(x,y,title,subtitle):
    fig.text(x,y,title,weight='bold',color=ink,fontsize=15,va='top')
    fig.text(x,y-.036,subtitle,color=muted,fontsize=9,va='top')

fig=plt.figure(figsize=(13.8,9.6),facecolor='white')
fig.text(.055,.965,'Original carriers in two real incidence controls',size=23,weight='bold',color=ink,va='top')
handles=[Line2D([],[],marker=shape,markersize=7,ls='none',color=color,label=f'Role {name}')
         for name,color,shape in roles]
fig.legend(handles=handles,loc='upper right',bbox_to_anchor=(.963,.967),frameon=False,
           handletextpad=.2,columnspacing=.9,ncol=3)
heading(.055,.883,'One cubic · 256 carriers','Gray segments are selected triples. The six dark segments form one grid.')
heading(.545,.883,'Nine translated copies · 54 carriers','One tile per copy. Column and row labels give its exact added offset.')
ax = fig.add_axes([.09,.547,.375,.235])
T=lambda p:(p[0]/16,p[1]/4096-14*p[0]/16)
draw(ax,all_edges,T,'#889aa7',.52,.46)
grid=window(panel,6,7)
draw(ax,grid[:3],T,'#352f59',1.2)
draw(ax,grid[3:],T,'#352f59',1.2,style='dashed')
points(ax,all_edges,T,16)
ax.set(xlabel='x / 16',ylabel='y / 4096 − 14x / 16')
basic(ax)
for row,v in enumerate((3,0,-1)):
    for col,u in enumerate((-1,0,3)):
        tile=fig.add_axes([.58+.118*col,.704-.084*row,.105,.075])
        # Tile axes subtract the stated offset, preserving native x,y scales.
        draw(tile,base,lambda p:p,'#6c8290',.75)
        points(tile,base,lambda p:p,6)
        tile.set(xlim=(-29,57),ylim=(-20,42),xticks=[],yticks=[])
        tile.set_facecolor('#f3f7f7')
        for sp in tile.spines.values(): sp.set_visible(False)
        if row==0: tile.set_title(f'Δx = {1009*u:+,}',fontsize=8,color=ink,pad=4)
        if col==0: tile.text(-.08,.5,f'{10007*v:+,}',transform=tile.transAxes,ha='right',
                             va='center',color=muted,fontsize=8)
fig.text(.548,.787,'Δy',fontsize=8,color=muted)
heading(.055,.455,'One secant reverses the view','Same four marks in affine coordinates centered on the secant through A₂₉ and A₃₁.')
heading(.545,.455,'One verified equality conflict per copy','Solid lines carry coefficient +1 and dashed lines −1 in the six-line certificate.')
ax=fig.add_axes([.09,.125,.375,.218])
L=lambda p:(p[0],(p[1]-(29**2+29*31+31**2)*p[0]+29*31*60)/1000)
ap=[cusp(29),cusp(31)]
view=[cusp(-70),cusp(-50)]
signs=[orient(*ap,p) for p in view]
assert signs[0]<0<signs[1]
ax.axhline(0,color='#514e63',ls='--',lw=1.1)
for q in view:
    for a in ap:
        xy=[L(q),L(a)]
        ax.plot(*zip(*xy),ls=':',lw=1.05,color='#748a97')
ax.scatter(*zip(*(L(p) for p in ap)),color=navy,s=33,zorder=3)
ax.scatter(*zip(*(L(p) for p in view)),color=amber,marker='^',s=48,zorder=3)
for p,txt,offset in zip(ap+view,['A₂₉','A₃₁','B₋₇₀   −','B₋₅₀   +'],
                        [(-18,-15),(2,8),(5,-3),(5,-1)]):
    ax.annotate(txt,L(p),xytext=offset,textcoords='offset points',size=9,color=ink)
ax.set(xlim=(-78,42),ylim=(-116,87),xlabel='Original x coordinate',ylabel='Signed secant residual / 1000')
basic(ax)
ax=fig.add_axes([.573,.125,.365,.218])
draw(ax,base[::2],lambda p:p,'#515267',1.8)
draw(ax,base[1::2],lambda p:p,'#515267',1.4,style='dashed')
points(ax,base,lambda p:p,40)
for p,txt,of in [((4,7),'start',(-29,7)),((51,38),'end',(-19,8))]:
    ax.scatter(*p,s=92,facecolors='none',edgecolors=navy,lw=1.15,zorder=5)
    ax.annotate(txt,p,xytext=of,textcoords='offset points',size=9,color=navy,weight='bold')
ax.set(xlim=(-29,57),ylim=(-22,46),xlabel='Local x coordinate',ylabel='Local y coordinate')
basic(ax)
fig.text(.055,.047,'Dotted sight lines and the dashed secant are diagnostic guides. Signs are exact determinants.',color=muted,fontsize=8)
fig.text(.545,.047,'The signed sum forces label(start) = label(end). The nine supports are disjoint.',color=muted,fontsize=8)
for fmt in ('png','pdf'):
    fig.savefig(OUT/f'original-carriers.{fmt}',dpi=150 if fmt=='png' else 220,
                metadata={'Title':'Original carriers in two real incidence controls'})
