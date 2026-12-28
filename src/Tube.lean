import Std
namespace Tube
abbrev Edge := Nat × Nat
-- Temporal link vertices are partitioned by spatial parity.
-- A face is the pair (even endpoint, odd endpoint) within one slab.
def Covered (E : List Edge) : Prop :=
  ∀ a b : Nat, (a,b) ∈ E →
    (∃ d, d ≠ b ∧ (a,d) ∈ E) ∧ (∃ c, c ≠ a ∧ (c,b) ∈ E)

theorem four (E : List Edge) (h : Covered E) (ne : E ≠ []) :
    4 ≤ E.length := by
  obtain ⟨a,b,ab⟩ : ∃ a b : Nat, (a,b) ∈ E := by
    cases E with
    | nil => contradiction
    | cons e _ => exact ⟨e.1,e.2,by simp⟩
  obtain ⟨⟨d,db,ad⟩,⟨c,ca,cb⟩⟩ := h a b ab
  obtain ⟨f,fa,fd⟩ := (h a d ad).2
  have nd : [(a,b),(a,d),(c,b),(f,d)].Nodup := by
    simp [Ne.symm db, db, Ne.symm ca, Ne.symm fa]
  have sub : [(a,b),(a,d),(c,b),(f,d)] ⊆ E := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> assumption
  exact nd.length_le_of_subset sub

-- Enough to identify the set, irrespective of enumeration.
theorem fill {C E : List Edge} (nd : C.Nodup) (sub : C ⊆ E)
    (le : E.length ≤ C.length) : ∀ e, e ∈ E ↔ e ∈ C := by
  intro e
  refine ⟨fun he => ?_, fun h => sub h⟩
  apply Classical.byContradiction
  intro hn
  have h := (List.nodup_cons.mpr ⟨hn,nd⟩).length_le_of_subset
    (show e :: C ⊆ E from by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact he
      · exact sub h)
  simp at h
  omega

abbrev Slabs := Nat → List Edge
def mass (E : Slabs) : Nat → Nat
  | 0 => 0
  | n+1 => mass E n + (E n).length
theorem mono (E : Slabs) {i n : Nat} (h : i ≤ n) : mass E i ≤ mass E n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [mass]; omega

-- A chain projects to a connected path of time slices. Each separating
-- Boolean cut must therefore cross an occupied edge, including the seam.
def Connects (L : Nat) (E : Slabs) : Prop :=
  ∀ color : Nat → Prop, ¬ (color 0 ↔ color 2) →
    ∃ s, s < L ∧ E s ≠ [] ∧ ¬ (color s ↔ color (if s+1 = L then 0 else s+1))

theorem routes {L : Nat} {E : Slabs} (con : Connects L E) :
    (E 0 ≠ [] ∧ E 1 ≠ []) ∨ ∀ g, 2 ≤ g → g < L → E g ≠ [] := by
  classical
  by_cases h : E 0 ≠ [] ∧ E 1 ≠ []
  · exact .inl h
  right
  intro g lo hi hg
  obtain ⟨f,hf,ef⟩ : ∃ f, f ≤ 1 ∧ E f = [] := by
    by_cases a : E 0 = []
    · exact ⟨0,by decide,a⟩
    · exact ⟨1,by decide,Classical.byContradiction (fun b => h ⟨a,b⟩)⟩
  obtain ⟨s,sl,occ,cross⟩ := con (fun t => f < t ∧ t ≤ g) (by simp; omega)
  have sf : s ≠ f := by rintro rfl; contradiction
  have sg : s ≠ g := by rintro rfl; contradiction
  apply cross
  split <;> omega

theorem backward {L : Nat} {E : Slabs} (cov : ∀ s, s < L → Covered (E s))
    (occ : ∀ g, 2 ≤ g → g < L → E g ≠ []) (n : Nat) (hn : n ≤ L) :
    4 * (n - 2) ≤ mass E n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := ih (by omega)
    rw [mass]
    by_cases b : 2 ≤ n
    · have := four _ (cov n hn) (occ n b hn)
      omega
    · omega

-- A unit step in one spatial coordinate flips parity even at the seam.
theorem flip44 (x rest : Nat) (_hx : x < 44) :
    (rest + (if x+1 = 44 then 0 else x+1)) % 2 ≠ (rest+x) % 2 := by
  split <;> omega

-- No-private-link condition restricted to the spatial bonds of the two
-- caps. Other spatial plaquettes, if any, are counted in extra.
def Caps (L extra : Nat) (C : List Edge) (E : Slabs) : Prop :=
  ∀ e ∈ C, (extra > 0 ∨ e ∈ E (L-1) ∨ e ∈ E 0) ∧
           (extra > 0 ∨ e ∈ E 2 ∨ e ∈ E 1)

def TubeOnly (L extra : Nat) (C : List Edge) (E : Slabs) : Prop :=
  extra = 0 ∧ (∀ e, e ∈ E 0 ↔ e ∈ C) ∧ (∀ e, e ∈ E 1 ↔ e ∈ C) ∧
  ∀ s, 2 ≤ s → s < L → E s = []

theorem forcing {L extra : Nat} {C : List Edge} {E : Slabs}
    (large : 4 < L) (nd : C.Nodup) (size : C.length = 4)
    (cov : ∀ s, s < L → Covered (E s)) (cap : Caps L extra C E)
    (con : Connects L E) :
    10 ≤ 2 + extra + mass E L ∧
    (2 + extra + mass E L = 10 → TubeOnly L extra C E) := by
  rcases routes con with ⟨a,b⟩|rev
  · have h0 := four _ (cov 0 (by omega)) a
    have h1 := four _ (cov 1 (by omega)) b
    have m := mono E (show 2 ≤ L by omega)
    have pair : mass E 2 = (E 0).length + (E 1).length := by simp [mass]
    refine ⟨by omega, fun eq => ?_⟩
    have z : extra = 0 := by omega
    have empty : ∀ s, 2 ≤ s → s < L → E s = [] := by
      intro s lo hi
      have u := mono E lo
      have v := mono E (show s+1 ≤ L by omega)
      rw [mass] at v
      apply List.length_eq_zero_iff.mp
      omega
    have both : ∀ e ∈ C, e ∈ E 0 ∧ e ∈ E 1 := by
      intro e he
      have h := cap e he
      simp [z, empty 2 (by decide) (by omega), empty (L-1) (by omega) (by omega)] at h
      exact h
    exact ⟨z,fill nd (fun {e} he => (both e he).1) (by omega),
      fill nd (fun {e} he => (both e he).2) (by omega),empty⟩
  · have := backward cov rev L (by omega)
    exact ⟨by omega,by intro; omega⟩

theorem at44 {extra : Nat} {C : List Edge} {E : Slabs}
    (nd : C.Nodup) (size : C.length = 4)
    (cov : ∀ s, s < 44 → Covered (E s)) (cap : Caps 44 extra C E)
    (con : Connects 44 E) :
    10 ≤ 2 + extra + mass E 44 ∧
    (2 + extra + mass E 44 = 10 → TubeOnly 44 extra C E) :=
  forcing (by decide) nd size cov cap con

#print axioms at44
#print axioms flip44
end Tube
