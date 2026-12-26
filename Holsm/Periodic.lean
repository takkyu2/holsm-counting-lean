module

public import Holsm.Ladder

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma four_cov (T A : G → Op E) (hc : ∀ z i, T z * A i = A (z+i) * T z)
    (p : AddChar G ℂ) (z : G) : T z * four p A = p z • (four p A * T z) := by
  rw [four,mul_smul_comm,smul_mul_assoc,smul_comm (p z),Finset.mul_sum,Finset.sum_mul]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addLeft z)
  intro i
  simp only [Equiv.coe_addLeft,mul_smul_comm,smul_mul_assoc,hc,← mul_smul,← p.map_add_eq_mul]
  rw [show z + -(z+i) = -i by abel]

/-- Physical periodic sequence on one charge sector at a time.
The scalar shift of the local Hamiltonian allows any energy origin. -/
structure Sector (s : Source) (T : s.G → Op s.E) (k : AddChar s.G ℂ) : Prop where
  full : s.inside = Finset.univ
  rep : Translations T
  ham : ∃ c : ℝ, s.K = bulk s.h + (c:ℂ) • 1
  fixed : ∃ n : ℤ, totalQ s.n = (n:ℂ) • 1
  inv : ∀ z, Commute (T z) s.K
  cov : ∀ z i, T z * s.n i = s.n (z+i) * T z
  ref : s.Ω ∈ momentum T k

variable {s : Source} {J r ε M : ℝ} {w : Band ε} {T : s.G → Op s.E}
  {k : AddChar s.G ℂ} {n : ℕ}

lemma Sector.move (h : Sector s T k) (m : Realized s J)
    (r : ℝ) (g : ℝ → ℂ) (p k' : AddChar s.G ℂ)
    (x : s.E) (hx : x ∈ momentum T k') :
    lineMode m r g p x ∈ momentum T (k'+p) := by
  have ha : s.probe = s.n := by
    classical
    funext i
    simp [Source.probe,h.full]
  have hh (z i) := mult_cov m.pos.1 (h.inv z) (h.cov z i) g r
  unfold lineMode LocalOp
  rw [ha]
  exact shift_momentum (four_cov _ _ hh p) hx

def rungCost (J r : ℝ) (w : Band ε) (n : ℕ) :=
  ((n:ℝ)+1)*(localCost J w.C r*(98*J))

lemma rung_pos (m : Realized s J) (hr : 0 < r) (w : Band ε) (n : ℕ) :
    0 < rungCost J r w n := by
  have hj := m.micro.grid.jpos
  have hh := local_cost_pos hj w.fast.1 hr
  unfold rungCost
  positivity

lemma ladder_exists (h : Sector s T k) (m : Realized s J)
    (hr : r ∈ Ioc (0:ℝ) 1) (w : Band ε) (hn : M+w.b*r < n*(w.a*r)) :
    Ladder s.K T (lineMode m r w.g) (w.a*r) (w.b*r) M (rungCost J r w n) := by
  let R := localCost J w.C r*(98*J)
  have hj := m.micro.grid.jpos
  have hR : 0 < R := mul_pos (local_cost_pos hj w.fast.1 hr.1) (by positivity)
  have hw := w.win
  have ht (x : s.G) : transfer s.K (LocalOp m r w.g x) (Icc (w.a*r) (w.b*r)) :=
    mult_transfer m.pos.1 hw hr.1 _
  have hd (x : s.E) (hx : x ∈ levels s.K (Iic (M+w.b*r))) :
      ∑ p : AddChar s.G ℂ, ‖star (lineMode m r w.g p) x‖^2 ≤ n*R*‖x‖^2 := by
    unfold lineMode
    rw [star_parseval]
    exact lowering_bound m.pos ht (LocalOp.row m hr w.fast) hR.le hn hx
  have hh : rungCost J r w n = n*R + R := by unfold rungCost R; ring
  refine ⟨m.pos.1,mul_pos hw.1 hr.1,mul_le_mul_of_nonneg_right hw.2.1 hr.1.le,
    (rung_pos m hr.1 w n).le,?_,h.move m _ _,?_,?_⟩
  · intro p
    rw [lineMode_eq]
    exact mult_transfer m.pos.1 hw hr.1 _
  · intro x hx
    rw [hh]
    exact (hd x (levels_mono s.K (Iic_subset_Iic.mpr
      (le_add_of_nonneg_right (mul_pos (hw.1.trans_le hw.2.1) hr.1).le)) hx)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR.le) (sq_nonneg _))
  · intro p x hx
    have hl : ‖star (lineMode m r w.g p) x‖^2 ≤ n*R*‖x‖^2 :=
      (Finset.single_le_sum (f:=fun q => ‖star (lineMode m r w.g q) x‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p)).trans (hd x hx)
    have hy := (le_abs_self _).trans ((energy_norm (spatial m r w.g w.g p) x).trans
      (mul_le_mul_of_nonneg_right (spatial_norm m hr w.fast w.fast p) (sq_nonneg _)))
    rw [← spatial_forward,forward_elem,← lineMode_eq m] at hy
    rw [hh]
    change _ ≤ R * ‖x‖^2 at hy
    linear_combination hl + hy

end Holsm
