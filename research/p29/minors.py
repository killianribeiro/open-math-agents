import sympy as sp
P = sp.symbols('p0 p1 q0 q1 r0 r1 s0 s1')
pts = [(P[0],P[1]),(P[2],P[3]),(P[4],P[5]),(P[6],P[7])]
rows = [[x*x-y*y, 2*x*y, x, y, 1] for x,y in pts]
M = sp.Matrix(rows)
mins = []
for j in range(5):
    sub = M[:, [k for k in range(5) if k!=j]]
    mins.append(sp.expand((-1)**j * sub.det()))
# perp expressions for labelling p q r s: pq ⟂ rs, ps ⟂ qr
def dot(a,b,c,d): return (a[0]-b[0])*(c[0]-d[0])+(a[1]-b[1])*(c[1]-d[1])
o1 = dot(pts[0],pts[1],pts[2],pts[3]); o2 = dot(pts[0],pts[3],pts[1],pts[2]); o3 = dot(pts[0],pts[2],pts[1],pts[3])
for j in range(2):
    print(j, sp.factor(mins[j]))
