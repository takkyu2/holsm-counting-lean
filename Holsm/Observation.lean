module

public import Holsm.Orbitals

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {ρ : ι → Plane} {w : ι → κ → ℝ} {J : ℝ}
variable {s : Source} {z : κ → s.G} {B : ι → s.G → Op s.E}

abbrev relabeled (s : Source) (z : κ → s.G) (w : ι → κ → ℝ) (B : ι → s.G → Op s.E) :=
  s.relabel (weave z w B)

namespace Observation

lemma realize (m : Observation s B J) (a : Stencil s.d ρ z w J) :
    Realized (relabeled s z w B) (more J) := by
  have hj := m.atoms.grid.jpos
  have hh := more_ge hj
  obtain ⟨W,Z,he,hz,hc,hw,hb⟩ := m.cut
  refine ⟨m.atoms.weave_micro a,m.pos,m.unit,W,Z,he,hz,fun i =>
    ⟨(hc i).1,weave_comm z w i fun a _ => (hc _).2 a⟩,hw.trans
      (mul_le_mul_of_nonneg_right hh (side_pos _).le),?_⟩
  intro i hi j h
  have h' : sep s.d i j ≤ s.width J := le_trans h (s.width_anti hj hh)
  refine ⟨(hb _ hi _ (h'.trans (le_add_of_nonneg_right hj.le))).1,weave_comm z w j ?_⟩
  intro a' k
  have h₁ : sep s.d j (j-z k) ≤ J := by rw [sep,sub_sub_cancel]; exact a.short k
  exact (hb i hi _ ((m.atoms.grid.tri ..).trans (add_le_add h' h₁))).2 a'

lemma single (m : Observation s B J) (a : ι) : LocalProbe s J (mask s B a) := by
  classical
  have hj := m.atoms.grid.jpos
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    unfold mask
    split <;> simp [m.atoms.charge]
  · intro i
    unfold mask
    split
    · exact m.atoms.amount _ _
    · rw [norm_zero]; exact hj.le
  · intro i j
    unfold mask
    split_ifs
    · exact m.atoms.abelian _ _ _ _
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _
  · intro i j h
    unfold mask
    split
    · exact m.atoms.off _ i j h
    · exact Commute.zero_right _
  · intro i
    unfold mask
    split
    · next hi =>
        obtain ⟨W,Z,he,_,hc,_,hb⟩ := m.cut
        rw [he,show bulk s.h + Z + W - bulk s.h = Z + W by abel]
        have ht : sep s.d i i ≤ s.width J+J := by
          rw [m.atoms.grid.sep_self,Source.width]
          have := side_pos s.G
          positivity
        exact ((hc i).2 a).add_left ((hb i hi i ht).2 a)
    · exact Commute.zero_right _

lemma decorate (m : Observation s B J) (a : Stencil s.d ρ z w J) :
    Decorated (relabeled s z w B) ρ z w B (more J) := by
  have hh := more_ge m.atoms.grid.jpos
  refine ⟨a.increase hh,rfl,fun i => ?_⟩
  have h := m.single i
  exact ⟨h.herm,fun j => (h.bound j).trans hh,h.abelian,
    fun i j h' => h.off i j (hh.trans_lt h'),h.exterior⟩

end Observation

variable {S : ℕ → Source}
variable {Z : ∀ i, κ → (S i).G} {A : ∀ i, ι → (S i).G → Op (S i).E}

def measured (m : ∀ i, Observation (S i) (A i) J) (ρ : ι → Plane) : Readout S :=
  fun r q i p => response (m i).pos.1 r (physicalMode q p ρ (mask (S i) (A i))) (S i).Ω

def observationNet (m : ∀ i, Observation (S i) (A i) J)
    (a : ∀ i, Stencil (S i).d ρ (Z i) w J)
    (l : Tendsto (fun i => side (S i).G) atTop atTop)
    (g : Tendsto (fun i => breadth (S i).d) atTop atTop)
    (hi : regularMask S) (hc : nearGround S) (h : BM34 S (measured m ρ)) : BulkNet :=
  let v := fun i => (m i).realize (a i)
  netOf v l g (nearGround.cold v hc)
    (BM34.interpolate v (fun i => (m i).decorate (a i)) g hi hc h)

end Holsm
