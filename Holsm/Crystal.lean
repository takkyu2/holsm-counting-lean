module

public import Holsm.ElectricShell
public import Holsm.TorusOrbit

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

namespace Crystal

variable {ι : Type} [Fintype ι] {J M : ℝ} {b : Crystal ι}

abbrev source (b : Crystal ι) : Source where
  G := b.G
  E := b.E
  d := b.d
  h := b.h
  n := fun i => ∑ a, b.B a i
  K := b.K
  Ω := b.Ω
  inside := Finset.univ

lemma Local.canonical (a : b.Local J) (hh : J ≤ M) (hJ : 10^20 ≤ M) :
    Canonical b.source b.B M b.τ b.k := by
  refine ⟨?_,rfl,a.pos,a.unit,a.rep,a.ham,a.fixed,a.trans,a.cov,mom_iff.mpr a.ref⟩
  refine ⟨a.shortest.grid a.periods hJ,a.herm,a.charge,
    fun i => (a.bound i).trans hh,fun i j => (a.amount i j).trans hh,
    fun i j h => a.disjoint i j (hh.trans_lt h),fun a' i j h => a.off a' i j (hh.trans_lt h),
    a.abelian,?_,?_⟩
  · intro i
    obtain ⟨n,hn⟩ := a.fixed
    rw [hn]
    exact (Commute.one_right _).smul_right _
  · apply integral_sum (n:=fun a => totalQ (b.B a))
    · exact fun i => integral_sum (a.integer i) (a.abelian i i)
    intro i j
    exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => a.abelian _ _ _ _

end Crystal

end Holsm
