# Exact checked endpoints and scope

`src/` holds the unchanged source files. Hashes in `SOURCES.sha256` match the earlier independent reviews. All quantifiers below are the standalone definitions, not imported original gauge-theory definitions.

## G1 — abstract projected tube counting

```lean
theorem Tube.at44 {extra : Nat} {C : List Edge} {E : Slabs}
    (nd : C.Nodup) (size : C.length = 4)
    (cov : ∀ s, s < 44 → Covered (E s)) (cap : Caps 44 extra C E)
    (con : Connects 44 E) :
    10 ≤ 2 + extra + mass E 44 ∧
    (2 + extra + mass E 44 = 10 → TubeOnly 44 extra C E)
```

This is a projected count and one-way equality implication. `Covered` requires a second distinct neighboring endpoint in each of the two bipartite roles; copies alone cannot satisfy coverage. `TubeOnly` identifies memberships, not enumeration, and does not independently imply total ten. Connectivity of projected times is not proof of connected actual plaquette support. The reverse route is possible and costs at least 170 at side 44; at side 4 a wrapped route can have total ten. The theorem checks side 44 specifically.

## G2 — spatial encodings and minimum nonempty slab

```lean
theorem Spatial.slabBound {B : List (Bond 44)} (h : NoPrivate B) (ne : B ≠ []) :
    4 ≤ B.length
```

`Spatial.edgeInj` gives injectivity of the encoded bond. `Spatial.sideTwo` documents failure of the canonical endpoint representation at side two. `NoPrivate` is an explicit premise, and the empty list is excluded. The geometry has no standalone implication about Haar integrals.

## G3 — temporal coverage is same-slab coverage

```lean
theorem Temporal.localIff (S : List Face) : Global S ↔ ∀ t, NoPrivate (slab S t)
```

Related source endpoints: `Temporal.oriented`, `Temporal.twoKeys`, `Temporal.seam`, `Temporal.duplicate`, `Temporal.crossSlab`. The canonical keys and slab projection belong to this standalone model; no original project compatibility theorem is supplied. Cross-slab merging is invalid, and identical duplicate occurrences cannot serve as distinct faces.

## G4 — cap projection and the counted bound

```lean
theorem Cap44.projected {S : List Face} {p : Point} {a : Plane}
    (h : Full S) (lo : Face.flat 0 p a ∈ S) (hi : Face.flat 2 p a ∈ S)
    (con : Tube.Connects 44 (edges S)) :
    10 ≤ 2 + extra S p a + Tube.mass (edges S) 44 ∧
    (2 + extra S p a + Tube.mass (edges S) 44 = 10 →
      Tube.TubeOnly 44 (extra S p a) (outline p a) (edges S))
```

`Cap44.caps` derives the necessary relaxation `Tube.Caps 44 (extra S p a) (outline p a) (edges S)` from `Full S` and the two cap memberships. `Full` is stronger than `Tube.Caps`; the converse is not established and is false for unrelated extra flats. `Tube.Connects` is supplied, not derived from actual shared-link paths. Projected count, total list length (especially repeated caps) and distinct support cardinality are different. Equality does not conclude original support uniqueness, embedding uniqueness, coefficient or physics.

## Deliberately out of scope

The actual Wilson finite covariance coefficient and Taylor remainder remain unproved in the original model; explicit geometric mapping, distinct support count, connectivity, cancellation, Haar contraction and physical limits are outside this package. No proof of a positive pairing in the original gauge theory, fixed-spacing mass gap, continuum positive energy gap, or novel physics is claimed. The bundled replay log includes 40 axiom reports and 38 printed signatures. The declarations of Tube.at44 and Tube.flip44 are in src/Tube.lean.
