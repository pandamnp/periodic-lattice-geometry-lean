import Spatial
namespace Temporal
open Spatial
abbrev Time := Fin 44
abbrev Point := Site 44
abbrev Bar := Bond 44
inductive Plane where | xy | xz | yz deriving DecidableEq
def axes : Plane → Axis × Axis
  | .xy => (.x,.y)
  | .xz => (.x,.z)
  | .yz => (.y,.z)
inductive Face where
  | wall (s : Time) (b : Bar)
  | flat (s : Time) (p : Point) (a : Plane)
  deriving DecidableEq
inductive Key where
  | clock (s : Time) (p : Point)
  | space (s : Time) (b : Bar)
  deriving DecidableEq

-- True traverses the positive key. False traverses that same link backwards.
abbrev Arc := Key × Bool
def boundary : Face → List Arc
  | .wall s b => [(.clock s b.1,true), (.space (inc s) b,true),
      (.clock s (tip b),false), (.space s b,false)]
  | .flat s p a =>
    let (i,j) := axes a
    [(.space s (p,i),true), (.space s (step p i,j),true),
     (.space s (step p j,i),false), (.space s (p,j),false)]

def keys (f : Face) := (boundary f).map Prod.fst
def touches (t : Time) (p : Point) (f : Face) := Key.clock t p ∈ keys f

theorem wallIff (t s : Time) (p : Point) (b : Bar) :
    touches t p (.wall s b) ↔ t = s ∧ Incident p b := by
  simp [touches,keys,boundary,Incident, and_or_left]

theorem flatNever (t s : Time) (p q : Point) (a : Plane) :
    ¬ touches t p (.flat s q a) := by
  cases a <;> simp [touches,keys,boundary,axes]

theorem reconstruct (t : Time) (p : Point) (f : Face) :
    touches t p f ↔ ∃ b, f = .wall t b ∧ Incident p b := by
  cases f with
  | flat s q a => simp [flatNever]
  | wall s b =>
    rw [wallIff]
    constructor
    · rintro ⟨rfl,h⟩; exact ⟨b,rfl,h⟩
    · rintro ⟨c,e,h⟩; cases e; exact ⟨rfl,h⟩

def pick (t : Time) : Face → Option Bar
  | .wall s b => if s = t then some b else none
  | .flat .. => none
def slab (S : List Face) (t : Time) := S.filterMap (pick t)
theorem pickIff (t : Time) (f : Face) (b : Bar) :
    pick t f = some b ↔ f = .wall t b := by
  cases f with
  | flat => simp [pick]
  | wall s c => by_cases h : s = t <;> simp [pick,h]

theorem slabIff (S : List Face) (t : Time) (b : Bar) :
    b ∈ slab S t ↔ Face.wall t b ∈ S := by
  simp [slab,List.mem_filterMap,pickIff]

theorem slabNodup {S : List Face} (h : S.Nodup) (t : Time) : (slab S t).Nodup := by
  induction S with
  | nil => simp [slab]
  | cons f S ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    cases e : pick t f with
    | none => simpa only [slab,List.filterMap_cons,e] using ih nd
    | some b =>
      have a : b ∉ slab S t := by
        rw [slabIff, ← (pickIff t f b).mp e]
        exact absent
      simpa only [slab,List.filterMap_cons,e] using List.nodup_cons.mpr ⟨a,ih nd⟩

theorem wallInjective {s t : Time} {b c : Bar}
    (h : (s,edge b) = (t,edge c)) : Face.wall s b = Face.wall t c := by
  obtain ⟨rfl,e⟩ := Prod.mk.inj h
  rw [edgeInj e]

theorem edgeNodup {B : List Bar} (h : B.Nodup) : (B.map edge).Nodup := by
  induction B with
  | nil => simp
  | cons b B ih =>
    obtain ⟨a,d⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih d⟩
    intro he
    obtain ⟨c,hc,e⟩ := List.mem_map.mp he
    exact a (edgeInj e ▸ hc)

-- A distinct face value is required. No hypothesis about spatial coverage.
def Global (S : List Face) : Prop :=
  ∀ f ∈ S, ∀ t p, touches t p f → ∃ g ∈ S, g ≠ f ∧ touches t p g

theorem localIff (S : List Face) : Global S ↔ ∀ t, NoPrivate (slab S t) := by
  constructor
  · intro h t b hb p hp
    obtain ⟨g,hg,ne,hit⟩ := h _ ((slabIff S t b).mp hb) t p
      ((wallIff t t p b).mpr ⟨rfl,hp⟩)
    obtain ⟨c,rfl,hc⟩ := (reconstruct t p g).mp hit
    exact ⟨c,(slabIff S t c).mpr hg,fun e => ne (congrArg (Face.wall t) e),hc⟩
  · intro h f hf t p hit
    obtain ⟨b,rfl,hb⟩ := (reconstruct t p f).mp hit
    obtain ⟨c,hc,ne,ic⟩ := h t b ((slabIff S t b).mpr hf) p hb
    exact ⟨_,(slabIff S t c).mp hc,fun e => ne (Face.wall.inj e).2,
      (wallIff t t p c).mpr ⟨rfl,ic⟩⟩

theorem covered {S : List Face} (h : Global S) (t : Time) :
    Tube.Covered ((slab S t).map edge) := project ((localIff S).mp h t)

theorem support {S : List Face} (nd : S.Nodup) (t : Time) :
    ((slab S t).map edge).Nodup := edgeNodup (slabNodup nd t)

theorem wallDistinct (s : Time) (b : Bar) : (keys (.wall s b)).Nodup := by
  have diff : b.1 ≠ tip b := by
    intro e
    exact flip b.1 b.2 (congrArg parity e.symm)
  simp [keys,boundary,diff,moves (by decide : 2 < 44)]

-- Both temporal keys together uniquely reconstruct the face.
theorem twoKeys (s : Time) (b : Bar) (f : Face) :
    touches s b.1 f ∧ touches s (tip b) f ↔ f = .wall s b := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨c,rfl,hc⟩ := (reconstruct _ _ _).mp h
    have diff : b.1 ≠ tip b := fun e => flip b.1 b.2 (congrArg parity e.symm)
    have eq : b = c := by
      apply unordered (by decide)
      rcases hc with a|a <;> rcases ((wallIff _ _ _ _).mp k).2 with d|d
      · exact (diff (a.trans d.symm)).elim
      · exact Or.inl ⟨a,d⟩
      · exact Or.inr ⟨a,d⟩
      · exact (diff (a.trans d.symm)).elim
    rw [eq]
  · rintro rfl
    exact ⟨(wallIff _ _ _ _).mpr ⟨rfl,.inl rfl⟩,(wallIff _ _ _ _).mpr ⟨rfl,.inr rfl⟩⟩

def endpoints : Key → (Time × Point) × (Time × Point)
  | .clock t p => ((t,p),(inc t,p))
  | .space t b => ((t,b.1),(t,tip b))
def walk (a : Arc) := if a.2 then endpoints a.1 else (endpoints a.1).swap
def Closed : List Arc → Prop
  | [a,b,c,d] => (walk a).2 = (walk b).1 ∧ (walk b).2 = (walk c).1 ∧
                  (walk c).2 = (walk d).1 ∧ (walk d).2 = (walk a).1
  | _ => False
theorem oriented (f : Face) : Closed (boundary f) := by
  cases f with
  | wall => exact ⟨rfl,rfl,rfl,rfl⟩
  | flat t p a => cases a <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem seam (b : Bar) :
    (Key.space 0 b,true) ∈ boundary (.wall 43 b) ∧
    touches 43 (tip b) (.wall 43 b) ∧ ¬ touches 0 (tip b) (.wall 43 b) := by
  have wrap : inc (43 : Time) = 0 := by decide
  simp [wallIff,boundary,wrap,Incident]

theorem duplicate (t : Time) (b : Bar) : ¬ Global [.wall t b,.wall t b] := by
  intro h
  obtain ⟨g,hg,ne,_⟩ := h (.wall t b) (by simp) t b.1
    ((wallIff _ _ _ _).mpr ⟨rfl,.inl rfl⟩)
  exact ne (by simpa using hg)

theorem crossSlab (s t : Time) (ne : s ≠ t) (b c : Bar) :
    ¬ Global [.wall s b,.wall t c] := by
  intro h
  obtain ⟨g,hg,d,k⟩ := h (.wall s b) (by simp) s b.1
    ((wallIff _ _ _ _).mpr ⟨rfl,.inl rfl⟩)
  simp [d] at hg
  subst g
  exact ne ((wallIff _ _ _ _).mp k).1

example (b : Bar) : ¬ Global [.wall 43 b,.wall 0 b] := crossSlab _ _ (by decide) _ _
example : Global [] := by simp [Global]
example (a : Plane) (p : Point) : Global [.flat 0 p a] := by
  intro f hf t q ht
  simp at hf
  subst f
  exact (flatNever _ _ _ _ _ ht).elim
end Temporal
#check Temporal.oriented
#print axioms Temporal.oriented
#check Temporal.wallDistinct
#print axioms Temporal.wallDistinct
#check Temporal.wallIff
#print axioms Temporal.wallIff
#check Temporal.flatNever
#print axioms Temporal.flatNever
#check Temporal.reconstruct
#print axioms Temporal.reconstruct
#check Temporal.twoKeys
#print axioms Temporal.twoKeys
#check Temporal.slabIff
#print axioms Temporal.slabIff
#check Temporal.wallInjective
#print axioms Temporal.wallInjective
#check Temporal.support
#print axioms Temporal.support
#check Temporal.localIff
#print axioms Temporal.localIff
#check Temporal.covered
#print axioms Temporal.covered
#check Temporal.seam
#print axioms Temporal.seam
#check Temporal.duplicate
#print axioms Temporal.duplicate
#check Temporal.crossSlab
#print axioms Temporal.crossSlab
