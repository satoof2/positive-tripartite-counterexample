"""Rebuild the m=6 certificate from the manuscript. Run with python3."""
import itertools
import json
from collections import Counter

import numpy as np


def check(condition, message):
    if not condition:
        raise ValueError(message)


def geometry():
    vertices = list(itertools.product(range(6), repeat=2))
    colors = [[v for v in vertices if sum(v) % 3 == i] for i in range(3)]
    a, b, c = colors
    steps = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
    neighbors = {(x, y): {((x+i) % 6, (y+j) % 6) for i, j in steps}
                 for x, y in vertices}
    triangles = {frozenset((u, v, t)) for u in a for v in neighbors[u] & set(b)
                 for t in neighbors[u] & neighbors[v] & set(c)}
    faces = []
    for step in [(1, 0), (0, 1)]:
        faces.append({frozenset(((x, y), ((x+step[0]) % 6, (y+step[1]) % 6),
                                 ((x+1) % 6, (y+1) % 6))) for x, y in vertices})
    check(list(map(len, colors)) == [12]*3, 'colors')
    check(list(map(len, faces)) == [36]*2 and faces[0].isdisjoint(faces[1])
          and set.union(*faces) == triangles, 'triangle enumeration')
    edges = {frozenset((v, u)) for v in vertices for u in neighbors[v]}
    for family in faces:
        counts = Counter(frozenset(pair) for face in family for pair in itertools.combinations(face, 2))
        check(counts == Counter({e: 1 for e in edges}) and len(edges) == 108, 'edge incidence')
    return a, b, c, neighbors, faces


def endpoint(family, rows, layers):
    z = np.zeros((24, 24, 36), dtype=np.int16)
    for i in range(24):
        z[i, i, :] = 1
        z[i, :, 12+i] = 1
    indexed = set()
    for face in family:
        a, b, c = sorted(face, key=lambda v: sum(v) % 3)
        cell = rows.index(a), rows.index(b), layers.index(c)
        z[cell] = 1
        indexed.add(cell)
    return z, indexed


def run():
    a, b, c, neighbors, families = geometry()
    rows = a+b
    (x, up), (y, low) = [endpoint(family, rows, c) for family in families]
    check((x >= 0).all() and (y >= 0).all() and np.any(x != y), 'endpoints')
    check(x.sum() == y.sum() == 1452, 'total')
    check(x.shape == (24,24,36), "shape")
    check(int(x.sum(axis=2)[0,0]) == 36 and int(x.sum(axis=1)[0,12]) == 24, "nonuniform witnesses")
    check(sum(x.sum(axis=a).size for a in range(3)) == 2304, "margin count")
    minima = []
    for axis in [2, 1, 0]:
        mx, my = x.sum(axis=axis), y.sum(axis=axis)
        np.testing.assert_array_equal(mx, my)
        minima.append(int(mx.min()))
    check(minima == [1]*3, 'margin minima')
    f = np.array([[0 if u == v else 1 if u in a and v in b and v in neighbors[u]
                   else 2 for v in rows] for u in rows])
    p = np.array([[int((v in neighbors[t]) == (v in a)) for v in rows] for t in c]
                 + (-f).tolist())
    w = f[:, :, None] - p.T[:, None, :] + p.T[None, :, :]
    check(w.min() == 0 and w.max() == 4 and (w*x).sum() == (w*y).sum() == 0, 'weights')
    check(np.array_equal(w == 0, (x+y) > 0), 'zero-weight support')

    # Build the entire row of the linear form at once by broadcasting each marginal.
    load = np.zeros_like(x)
    mutation = None
    checked = 0
    for i, u in enumerate(rows):
        for v in sorted(neighbors[u]):
            ell = np.zeros_like(x)
            if v in c:
                t = c.index(v)
                sign = 1 if u in a else -1
                ell[i, :, t] += sign
                ell[:, i, t] -= sign
                incident = [(h,j,k) for h,j,k in up | low if k == t and (h == i or j == i)]
            elif u in a and v in b:
                j = rows.index(v)
                ell[i, j, :] += 1
                ell[:, j, 12+i] -= 1
                ell[j, :, 12+i] += 1
                incident = [(h,bj,k) for h,bj,k in up | low if (h,bj) == (i,j)]
                if mutation is None:
                    bad = ell.copy()
                    bad[:, j, 12+i] += 2
                    cell = (i, j, 12+i)
                    check(w[cell] == 0 and bad[cell] == 2 and ell[cell] == 0, 'mutation sensitivity')
                    mutation = dict(edge=[u,v], cell=cell, expected=0, observed=int(bad[cell]))
            else:
                continue
            check(len(incident) == 2 and (ell*x).sum() == (ell*y).sum() == 1, ('endpoint edge', u,v))
            for cell in incident:
                ell[cell] -= 1
            bad_cells = (w == 0) & (ell != 0)
            if bad_cells.any():
                raise ValueError(('residual',u,v,np.argwhere(bad_cells)[0]))
            load += abs(ell)
            checked += 1
    check(checked == 108 and load.max() == 2, 'column load')
    cycles = check_cycles()
    return dict(cycles=cycles, margin_components=2304, nonuniform_witnesses=[36,24], original_layers=[0,11], auxiliary_layers=[12,35], colors=[12]*3,
                face_counts=[len(up),len(low)], edges=checked, cells=x.size,
                endpoint_totals=[int(x.sum()),int(y.sum())], margin_minima_IJ_IK_JK=minima,
                weights=np.bincount(w.ravel()).tolist(), residual_loads=np.bincount(load.ravel()).tolist(),
                mutation=mutation)



def check_cycles():
    m = 6
    edge_counts = Counter()
    families = []
    all_faces = set(itertools.product(range(2), range(m), range(m)))
    for a,b in [((1,0),(0,0)), ((0,-1),(0,0)), ((1,0),(0,-1))]:
        family = []
        for i in range(m):
            x,y = (0,i) if a == (1,0) else (i,0)
            cycle = []
            for _ in range(m):
                cycle.extend([(0,x,y),(1,(x+a[0])%m,(y+a[1])%m)])
                x,y = (x+a[0]-b[0])%m,(y+a[1]-b[1])%m
            check(len(set(cycle)) == 12, 'simple cycle')
            family.append(set(cycle))
            edge_counts.update(frozenset(e) for e in zip(cycle,cycle[1:]+cycle[:1]))
        check(set.union(*family) == all_faces and sum(map(len,family)) == 72, 'cycle partition')
        families.append(family)
    expected = {frozenset(((0,x,y),(1,(x+dx)%m,(y+dy)%m)))
                for x,y in itertools.product(range(m),repeat=2) for dx,dy in [(0,0),(1,0),(0,-1)]}
    check(set(edge_counts) == expected and Counter(edge_counts.values()) == {2:108}, 'edge multiplicity')
    intersections = Counter(len(c & d) for f,g in itertools.combinations(families,2) for c in f for d in g)
    check(intersections == {2:108}, 'cross-family intersections')
    feasible = [h for h in itertools.product(range(7),repeat=3)
                if all(h[i]*h[j] >= 16 for i,j in itertools.combinations(range(3),2))]
    check(min(map(sum,feasible)) == 12, 'mixed-cycle bound')
    return dict(families=3, cycles_per_family=6, cycle_length=12,
                edge_multiplicity=dict(Counter(edge_counts.values())), intersections=dict(intersections),
                minimum_feasible_mixed_sum=12)

if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
