import Tube
namespace Spatial
inductive Axis where | x | y | z deriving DecidableEq
abbrev Site (n : Nat) := Fin n × Fin n × Fin n
abbrev Bond (n : Nat) := Site n × Axis
variable {n : Nat}

def inc (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

def step (p : Site n) : Axis → Site n
  | .x => (inc p.1,p.2.1,p.2.2)
  | .y => (p.1,inc p.2.1,p.2.2)
  | .z => (p.1,p.2.1,inc p.2.2)

def parity (p : Site n) := (p.1.val + p.2.1.val + p.2.2.val) % 2
def tip (b : Bond n) := step b.1 b.2
def ends (b : Bond n) : Site n × Site n :=
  if parity b.1 = 0 then (b.1,tip b) else (tip b,b.1)

theorem flip (p : Site 44) (a : Axis) : parity (step p a) ≠ parity p := by
  cases a <;> simp only [parity,step,inc] <;> split <;> simp only <;> omega

theorem moves (hn : 2 < n) (i : Fin n) : inc i ≠ i := by
  unfold inc
  split <;> simp only [Ne, Fin.ext_iff] <;> omega

theorem twice (hn : 2 < n) (i : Fin n) : inc (inc i) ≠ i := by
  have spec (j : Fin n) : (inc j).val = j.val + 1 ∨ ((inc j).val = 0 ∧ j.val+1 = n) := by
    unfold inc
    split
    · exact .inl rfl
    · exact .inr ⟨rfl,by omega⟩
  have h := spec i
  have k := spec (inc i)
  intro he
  rw [he] at k
  omega

theorem axisUnique (hn : 2 < n) (p : Site n) (a b : Axis)
    (h : step p a = step p b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [step, moves hn, Ne.symm (moves hn _)] at h

theorem noReverse (hn : 2 < n) (p : Site n) (a b : Axis) :
    step (step p a) b ≠ p := by
  obtain ⟨x,y,z⟩ := p
  cases a <;> cases b <;> simp [step, moves hn, twice hn]

theorem unordered (hn : 2 < n) (b c : Bond n)
    (h : (b.1 = c.1 ∧ tip b = tip c) ∨ (b.1 = tip c ∧ tip b = c.1)) :
    b = c := by
  obtain ⟨p,a⟩ := b
  obtain ⟨q,d⟩ := c
  simp only [tip] at h
  rcases h with ⟨rfl,h⟩ | ⟨h,rfl⟩
  · rw [axisUnique hn p a d h]
  · exact (noReverse hn p a d h.symm).elim

theorem endsInj (hn : 2 < n) {b c : Bond n} (h : ends b = ends c) : b = c := by
  apply unordered hn
  unfold ends at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

def code (p : Site 44) := p.1.val + 44 * (p.2.1.val + 44 * p.2.2.val)
theorem codeInj {p q : Site 44} (h : code p = code q) : p = q := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨u,v,w⟩ := q
  simp only [code] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

def edge (b : Bond 44) : Tube.Edge := (code (ends b).1, code (ends b).2)
theorem edgeInj {b c : Bond 44} (h : edge b = edge c) : b = c :=
  endsInj (by decide) (Prod.ext (codeInj (congrArg Prod.fst h)) (codeInj (congrArg Prod.snd h)))

def Incident (p : Site 44) (b : Bond 44) := p = b.1 ∨ p = tip b
theorem ordered (b : Bond 44) :
    parity (ends b).1 = 0 ∧ parity (ends b).2 = 1 := by
  have h : parity (tip b) ≠ parity b.1 := flip _ _
  have h1 : parity b.1 < 2 := Nat.mod_lt _ (by decide)
  have h2 : parity (tip b) < 2 := Nat.mod_lt _ (by decide)
  unfold ends
  split <;> simp only <;> omega

theorem roles (p : Site 44) (b : Bond 44) :
    Incident p b ↔ p = (ends b).1 ∨ p = (ends b).2 := by
  unfold Incident ends
  split
  · exact Iff.rfl
  · exact or_comm

theorem neighbor {b c : Bond 44} (ne : c ≠ b) :
    (Incident (ends b).1 c → (edge c).1 = (edge b).1 ∧ (edge c).2 ≠ (edge b).2) ∧
    (Incident (ends b).2 c → (edge c).2 = (edge b).2 ∧ (edge c).1 ≠ (edge b).1) := by
  have incompatible : ∀ u v : Bond 44, (ends u).1 ≠ (ends v).2 := by
    intro u v h
    have k := (ordered u).1
    rw [h,(ordered v).2] at k
    contradiction
  constructor
  · intro h
    rcases (roles _ _).mp h with e | e
    · have k : (edge c).1 = (edge b).1 := congrArg code e.symm
      exact ⟨k, fun f => ne (edgeInj (Prod.ext k f))⟩
    · exact (incompatible b c e).elim
  · intro h
    rcases (roles _ _).mp h with e | e
    · exact (incompatible c b e.symm).elim
    · have k : (edge c).2 = (edge b).2 := congrArg code e.symm
      exact ⟨k, fun f => ne (edgeInj (Prod.ext f k))⟩

def NoPrivate (B : List (Bond 44)) : Prop :=
  ∀ b ∈ B, ∀ p, Incident p b → ∃ c ∈ B, c ≠ b ∧ Incident p c

theorem project {B : List (Bond 44)} (h : NoPrivate B) : Tube.Covered (B.map edge) := by
  intro a d had
  obtain ⟨b,hb,e⟩ := List.mem_map.mp had
  obtain ⟨c,hc,nc,ic⟩ := h b hb _ ((roles _ _).mpr (.inl rfl))
  obtain ⟨f,hf,nf,iF⟩ := h b hb _ ((roles _ _).mpr (.inr rfl))
  obtain ⟨ca,cd⟩ := (neighbor nc).1 ic
  obtain ⟨fd,fa⟩ := (neighbor nf).2 iF
  rw [e] at ca cd fd fa
  exact ⟨⟨_,cd,List.mem_map.mpr ⟨c,hc,Prod.ext ca rfl⟩⟩,
         ⟨_,fa,List.mem_map.mpr ⟨f,hf,Prod.ext rfl fd⟩⟩⟩

theorem slabBound {B : List (Bond 44)} (h : NoPrivate B) (ne : B ≠ []) :
    4 ≤ B.length := by
  simpa using Tube.four _ (project h) (by simpa using ne)

-- All three seams, same vertex different axes, and the sharp side-two failure.
example : edge ((43,0,0),.x) = (0,43) := by decide
example : edge ((0,43,0),.y) = (0,1892) := by decide
example : edge ((0,0,43),.z) = (0,83248) := by decide
example : edge ((0,0,0),.x) ≠ edge ((0,0,0),.y) := by decide
example : edge ((43,0,0),.x) ≠ edge ((0,0,0),.x) := by decide
theorem sideTwo : ∃ b c : Bond 2, b ≠ c ∧ ends b = ends c :=
  ⟨((0,0,0),.x), ((1,0,0),.x), by decide⟩
end Spatial
#check Spatial.flip
#print axioms Spatial.flip
#check Spatial.ordered
#print axioms Spatial.ordered
#check Spatial.codeInj
#print axioms Spatial.codeInj
#check Spatial.noReverse
#print axioms Spatial.noReverse
#check Spatial.unordered
#print axioms Spatial.unordered
#check Spatial.endsInj
#print axioms Spatial.endsInj
#check Spatial.edgeInj
#print axioms Spatial.edgeInj
#check Spatial.neighbor
#print axioms Spatial.neighbor
#check Spatial.project
#print axioms Spatial.project
#check Spatial.slabBound
#print axioms Spatial.slabBound
#check Spatial.sideTwo
#print axioms Spatial.sideTwo
