#!/usr/bin/env python3
"""Original vector diagrams for the Cartesian UAM classification paper."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'papers'/'figures'
OUT.mkdir(parents=True, exist_ok=True)
plt.rcParams.update({'font.family':'DejaVu Serif','font.size':9,'mathtext.fontset':'cm',
                     'pdf.fonttype':42,'ps.fonttype':42,'savefig.transparent':False})
BLUE='#2B6292'; GOLD='#A66A24'; GREEN='#26756F'; RED='#A6433F'; EDGE='#687583'; GRAY='#26323D'
def graph(ax,coords,edges,color=BLUE,size=35):
    for i,j in edges:
        x,y=coords[i],coords[j]
        ax.plot([x[0],y[0]],[x[1],y[1]],c=EDGE,lw=1.35,zorder=1,solid_capstyle='round')
    xy=list(coords.values())
    ax.scatter([v[0] for v in xy],[v[1] for v in xy],s=size,facecolor=color,edgecolor='white',linewidth=.7,zorder=2)
    ax.set_aspect('equal'); ax.set_axis_off()
def circle_coords(n,rot=math.pi/2):
    return {i:(.68*math.cos(rot+2*math.pi*i/n),.68*math.sin(rot+2*math.pi*i/n)) for i in range(n)}
fig,axs=plt.subplots(2,3,figsize=(6.65,3.25))
data=[
 (r'$E=K_2$',{0:(-.63,0),1:(.63,0)},[(0,1)],r'$\omega/a=2$',r'$\mathbb{E}\cos x=0$',BLUE),
 (r'$T=K_3$',circle_coords(3),list(combinations(range(3),2)),r'$\omega/a=3$',r'$\mathbb{E}\cos x=-1/2$',BLUE),
 (r'$P=P_3$',{0:(-.72,0),1:(0,0),2:(.72,0)},[(0,1),(1,2)],r'$\omega/a=\sqrt{2}$',r'$\mathbb{E}\cos x=0,\;\mathbb{E}\cos 2x=-1/3$',BLUE),
 (r'$Q=K_4$',circle_coords(4,math.pi/4),list(combinations(range(4),2)),r'$\omega/a=4$',r'$\cos x=-1$',GOLD),
 (r'$Q=C_4$',circle_coords(4,math.pi/4),[(i,(i+1)%4) for i in range(4)],r'$\omega/a=4$',r'$\cos x=-1$',GOLD),
 (r'$S=K_{1,3}$',circle_coords(3)|{3:(0,0)},[(3,i) for i in range(3)],r'$\omega/a=\sqrt{3}$',r'$\cos x=-1/2$',GOLD)
]
# Exact topology checks: no crossing is treated as a vertex.
assert [len(d[2]) for d in data]==[1,3,2,6,4,3]
for ax,(title,coords,edges,rate,moment,c) in zip(axs.flat,data):
    graph(ax,coords,edges,c); ax.set_xlim(-1.12,1.12);ax.set_ylim(-1.03,1.1)
    ax.text(.5,.99,title,transform=ax.transAxes,ha='center',va='top',color=GRAY,fontsize=10)
    ax.text(.5,.10,rate,transform=ax.transAxes,ha='center',va='bottom',color=GRAY,fontsize=8.8)
    ax.text(.5,-.025,moment,transform=ax.transAxes,ha='center',va='top',color=c,fontsize=8.4)
fig.subplots_adjust(left=.04,right=.96,bottom=.09,top=.98,wspace=.20,hspace=.27)
fig.savefig(OUT/'elementary-factors.pdf',metadata={'Title':'Elementary graph factors and their cosine conditions','Author':''})
plt.close(fig)

fig=plt.figure(figsize=(6.65,2.9))
gs=fig.add_gridspec(2,2,height_ratios=[1.15,1],hspace=.40,wspace=.25)
def grid(ax,m,n,color,title,verdict):
    for i in range(m):
        for j in range(n):
            if i+1<m:ax.plot([j,j],[i,i+1],c=BLUE,lw=1.5,zorder=1)
            if j+1<n:ax.plot([j,j+1],[i,i],c=GREEN,lw=1.5,zorder=1)
    ax.scatter([j for i in range(m) for j in range(n)],[i for i in range(m) for j in range(n)],s=40,c=GRAY,edgecolor='white',linewidth=.65,zorder=2)
    ax.set_aspect('equal');ax.set_xlim(-.35,n-.65);ax.set_ylim(-.25,max(m-1,1)+.25);ax.set_axis_off()
    ax.set_title(title,fontsize=10,pad=1.0)
    ax.text(.5,-.04,verdict,transform=ax.transAxes,ha='center',va='top',fontsize=9,color=color)
grid(fig.add_subplot(gs[0,0]),2,3,GREEN,r'(a) $K_2$ □ $P_3$',r'$\mathrm{UAM}\;\checkmark$')
# Avoid reliance on mathtext checkmark glyph by using textual symbolic labels.
ax=fig.add_subplot(gs[0,1]);grid(ax,3,3,RED,r'(b) $P_3$ □ $P_3$',r'$\mathrm{UAM}\;\times$')
# Replace checkmark with plain math symbol plus label to support all renderers.
fig.axes[0].texts[-1].set_text('UAM ✓')
fig.axes[1].texts[-1].set_text('UAM ×')
ax=fig.add_subplot(gs[1,:])
A=[Fraction(h,4) for h in range(1,9,2)]
B=[Fraction(2*h,9) for h in range(1,10) if h%3 and Fraction(2*h,9)<=2]
assert not set(A)&set(B)
for y,ts,c in [(1,A,GOLD),(0,B,BLUE)]:
    ax.hlines(y,0,2,color='#a7b0b9',lw=.9)
    ax.scatter([float(t) for t in ts],[y]*len(ts),s=35,color=c,edgecolor='white',lw=.5,zorder=3)
ax.set_xlim(-.025,2.025);ax.set_ylim(-.39,1.36)
ax.set_yticks([1,0],[r'$A:\;h/4$ (odd $h$)',r'$B:\;2h/9$ ($3\nmid h$)'])
ax.set_xticks([0,.5,1,1.5,2]);ax.set_xticklabels(['0','1/2','1','3/2','2'])
ax.set_xlabel(r'$t/\pi$',labelpad=1)
ax.set_title(r'(c) $K_2$ □ $K_2$ □ $K_3$ □ $K_3$',fontsize=10,pad=1)
for loc in ['top','left','right']:ax.spines[loc].set_visible(False)
ax.spines['bottom'].set_color('#a7b0b9');ax.tick_params(axis='y',length=0,pad=5);ax.tick_params(axis='x',length=3,pad=2)
fig.subplots_adjust(left=.21,right=.965,bottom=.12,top=.93)
fig.savefig(OUT/'product-obstructions.pdf',metadata={'Title':'Cartesian graph products and incompatible observation clocks','Author':''})
plt.close(fig)
