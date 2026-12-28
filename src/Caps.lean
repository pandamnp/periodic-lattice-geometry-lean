import Temporal
namespace Cap44
open Temporal Spatial

-- The four spatial keys in boundary traversal order, forgetting signs.
def rim (p : Point) (a : Plane) : List Bar :=
  let (i,j) := axes a
  [(p,i),(step p i,j),(step p j,i),(p,j)]

theorem flatIff (t s : Time) (b : Bar) (p : Point) (a : Plane) :
    Key.space t b ∈ keys (.flat s p a) ↔ t = s ∧ b ∈ rim p a := by
  cases a <;> simp [keys,boundary,rim,axes,and_or_left]

theorem wallIff (t s : Time) (b c : Bar) :
    Key.space t b ∈ keys (.wall s c) ↔ (t = inc s ∨ t = s) ∧ b = c := by
  simp [keys,boundary,or_and_right]

theorem rimDistinct (p : Point) (a : Plane) : (rim p a).Nodup := by
  have h : ∀ i, p ≠ step p i := fun i e => flip p i (congrArg parity e.symm)
  cases a <;> simp [rim,axes,h,fun i => Ne.symm (h i)]

def outline (p : Point) (a : Plane) := (rim p a).map edge
theorem distinct (p : Point) (a : Plane) : (outline p a).Nodup :=
  edgeNodup (rimDistinct p a)
theorem size (p : Point) (a : Plane) : (outline p a).length = 4 := by
  cases a <;> rfl

-- Count only spatial faces other than the two designated caps.
def other (p : Point) (a : Plane) (f : Face) : Bool :=
  match f with
  | .wall .. => false
  | .flat .. => decide (f ≠ .flat 0 p a ∧ f ≠ .flat 2 p a)
def extra (S : List Face) (p : Point) (a : Plane) := (S.filter (other p a)).length

def edges (S : List Face) (s : Nat) : List Tube.Edge :=
  if h : s < 44 then (slab S ⟨s,h⟩).map edge else []

theorem edgeIff (S : List Face) (s : Time) (b : Bar) :
    edge b ∈ edges S s.val ↔ Face.wall s b ∈ S := by
  simp only [edges,dite_eq_left s.isLt,List.mem_map]
  constructor
  · rintro ⟨c,hc,eq⟩
    exact slabIff S s b |>.mp (edgeInj eq ▸ hc)
  · exact fun h => ⟨b,(slabIff S s b).mpr h,rfl⟩

-- This premise quantifies over every canonical key, including spatial keys.
def Full (S : List Face) : Prop :=
  ∀ f ∈ S, ∀ k ∈ keys f, ∃ g ∈ S, g ≠ f ∧ k ∈ keys g

def Second (S : List Face) (t : Time) (p : Point) (a : Plane) (b : Bar) : Prop :=
  ∃ g ∈ S, g ≠ .flat t p a ∧ Key.space t b ∈ keys g

-- Exact local classification, before weakening to the count escape in Tube.Caps.
theorem secondIff (S : List Face) (t : Time) (p : Point) (a : Plane) (b : Bar) :
    Second S t p a b ↔
    (∃ q d, Face.flat t q d ∈ S ∧ Face.flat t q d ≠ .flat t p a ∧ b ∈ rim q d) ∨
    (∃ s, t = inc s ∧ Face.wall s b ∈ S) ∨ Face.wall t b ∈ S := by
  constructor
  · rintro ⟨g,hg,ne,hk⟩
    cases g with
    | flat s q d =>
      obtain ⟨rfl,hr⟩ := (flatIff _ _ _ _ _).mp hk
      exact .inl ⟨q,d,hg,ne,hr⟩
    | wall s c =>
      obtain ⟨he,rfl⟩ := (wallIff _ _ _ _).mp hk
      rcases he with ht|rfl
      · exact .inr (.inl ⟨s,ht,hg⟩)
      · exact .inr (.inr hg)
  · rintro (⟨q,d,hg,ne,hr⟩|⟨s,ht,hg⟩|hg)
    · exact ⟨_,hg,ne,(flatIff _ _ _ _ _).mpr ⟨rfl,hr⟩⟩
    · exact ⟨_,hg,by simp,(wallIff _ _ _ _).mpr ⟨.inl ht,rfl⟩⟩
    · exact ⟨_,hg,by simp,(wallIff _ _ _ _).mpr ⟨.inr rfl,rfl⟩⟩

theorem incInj {s u : Time} (e : inc s = inc u) : s = u := by
  have spec (i : Time) : (inc i).val = i.val + 1 ∨ ((inc i).val = 0 ∧ i.val = 43) := by
    unfold inc
    split
    · exact .inl rfl
    · exact .inr ⟨rfl,by omega⟩
  have h := spec s
  rw [e] at h
  have k := spec u
  apply Fin.ext
  omega

theorem alternatives {S : List Face} {p : Point} {a : Plane} {b : Bar}
    {t u : Time} (prev : inc u = t) (h : Second S t p a b) :
    extra S p a > 0 ∨ edge b ∈ edges S u.val ∨ edge b ∈ edges S t.val := by
  rw [edgeIff,edgeIff]
  rcases (secondIff _ _ _ _ _).mp h with ⟨q,d,hg,ne,_⟩|⟨s,e,hg⟩|hg
  · left
    have diff : ∀ r, Face.flat t q d ≠ .flat r p a := by
      intro r he
      obtain ⟨rfl,rfl,rfl⟩ := Face.flat.inj he
      exact ne rfl
    have hm : Face.flat t q d ∈ S.filter (other p a) :=
      List.mem_filter.mpr ⟨hg,by simp [other,diff]⟩
    exact List.length_pos_of_mem hm
  · have eq := incInj (prev.trans e)
    subst s
    exact .inr (.inl hg)
  · exact .inr (.inr hg)

theorem caps {S : List Face} {p : Point} {a : Plane}
    (h : Full S) (lo : Face.flat 0 p a ∈ S) (hi : Face.flat 2 p a ∈ S) :
    Tube.Caps 44 (extra S p a) (outline p a) (edges S) := by
  intro e he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
  have low : Second S 0 p a b := h _ lo _ ((flatIff 0 0 b p a).mpr ⟨rfl,hb⟩)
  have high : Second S 2 p a b := h _ hi _ ((flatIff 2 2 b p a).mpr ⟨rfl,hb⟩)
  have lowAlt := alternatives (u := 43) (by decide) low
  have highAlt := alternatives (u := 1) (by decide) high
  exact ⟨lowAlt,highAlt.imp_right Or.symm⟩

theorem temporal {S : List Face} (h : Full S) (s : Nat) (hs : s < 44) :
    Tube.Covered (edges S s) := by
  have g : Global S := fun f hf t p hp => h f hf (.clock t p) hp
  simp only [edges,dite_eq_left hs]
  exact covered g ⟨s,hs⟩

theorem projected {S : List Face} {p : Point} {a : Plane}
    (h : Full S) (lo : Face.flat 0 p a ∈ S) (hi : Face.flat 2 p a ∈ S)
    (con : Tube.Connects 44 (edges S)) :
    10 ≤ 2 + extra S p a + Tube.mass (edges S) 44 ∧
    (2 + extra S p a + Tube.mass (edges S) 44 = 10 →
      Tube.TubeOnly 44 (extra S p a) (outline p a) (edges S)) :=
  Tube.at44 (distinct p a) (size p a) (temporal h) (caps h lo hi) con

-- Seam and upper cap: all four neighboring slabs are possible.
example (p : Point) (a : Plane) (b : Bar) :
    Second [.wall 43 b] 0 p a b ∧ Second [.wall 0 b] 0 p a b ∧
    Second [.wall 1 b] 2 p a b ∧ Second [.wall 2 b] 2 p a b := by
  simp [Second,wallIff,show inc (43 : Time) = 0 by decide,show inc (1 : Time) = 2 by decide]
example (p : Point) (a : Plane) (b : Bar) :
    ¬ Second [.flat 0 p a,.flat 0 p a,.flat 2 p a,.wall 1 b] 0 p a b := by
  simp [Second,wallIff,flatIff,show inc (1 : Time) = 2 by decide]
example (p : Point) (a : Plane) (b c : Bar) (ne : b ≠ c) :
    ¬ Second [.wall 43 c,.wall 0 c] 0 p a b := by
  simp [Second,wallIff,ne]
example (p : Point) : Second [.flat 0 p .xz] 0 p .xy (p,.x) := by
  simp [Second,flatIff,rim,axes]
example (p : Point) (a : Plane) :
    Global [.flat 0 p a,.flat 2 p a] ∧ ¬ Full [.flat 0 p a,.flat 2 p a] := by
  constructor
  · intro f hf t q ht
    simp at hf
    rcases hf with rfl|rfl <;> exact (flatNever _ _ _ _ _ ht).elim
  · intro h
    have hb : (p,(axes a).1) ∈ rim p a := by cases a <;> simp [rim,axes]
    have k : Second [.flat 0 p a,.flat 2 p a] 0 p a (p,(axes a).1) :=
      h (.flat 0 p a) (by simp) _ ((flatIff _ _ _ _ _).mpr ⟨rfl,hb⟩)
    simp [Second,flatIff] at k

-- Concrete positive control crossing both spatial seams.
def corner : Point := (43,43,0)
def sample : List Face :=
  [.flat 0 corner .xy,.flat 2 corner .xy] ++
  (rim corner .xy).map (.wall 0) ++ (rim corner .xy).map (.wall 1)
def checkFull (S : List Face) : Bool :=
  S.all fun f => (keys f).all fun k =>
    S.any fun g => decide (g ≠ f) && decide (k ∈ keys g)
theorem sound {S : List Face} (h : checkFull S = true) : Full S := by
  simpa only [checkFull,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,Full] using h
set_option maxRecDepth 4000 in
theorem sampleFull : Full sample := sound (by decide)
theorem sampleCaps :
    Tube.Caps 44 0 (outline corner .xy) (edges sample) := by
  have h := caps (p := corner) (a := .xy) sampleFull (by decide) (by decide)
  exact h
example : sample.Nodup ∧ sample.length = 10 ∧ extra sample corner .xy = 0 := by decide
end Cap44
#check Cap44.flatIff
#print axioms Cap44.flatIff
#check Cap44.wallIff
#print axioms Cap44.wallIff
#check Cap44.distinct
#print axioms Cap44.distinct
#check Cap44.size
#print axioms Cap44.size
#check Cap44.edgeIff
#print axioms Cap44.edgeIff
#check Cap44.secondIff
#print axioms Cap44.secondIff
#check Cap44.incInj
#print axioms Cap44.incInj
#check Cap44.alternatives
#print axioms Cap44.alternatives
#check Cap44.caps
#print axioms Cap44.caps
#check Cap44.temporal
#print axioms Cap44.temporal
#check Cap44.projected
#print axioms Cap44.projected
#check Cap44.sampleFull
#print axioms Cap44.sampleFull
#check Cap44.sampleCaps
#print axioms Cap44.sampleCaps
