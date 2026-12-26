module

public import Holsm.Guard

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace Holsm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma act_contract {X : Op E} (h : ‖X‖ ≤ 1) (x : E) : ‖X x‖ ≤ ‖x‖ :=
  (X.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h)

variable [FiniteDimensional ℂ E]

lemma bracket_sym (X Y : Op E) : ‖bracket X Y‖ = ‖bracket Y X‖ := by
  rw [bracket_sign X Y,norm_neg]

lemma bracket_outer {X : Op E} (hx : ‖X‖ ≤ 1) (Y : Op E) :
    ‖bracket X (bracket Y X)‖ ≤ 2 * ‖bracket X Y‖ := by
  refine (bracket_norm ..).trans ?_
  rw [bracket_sym Y X]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

namespace BulkNet

variable {N : BulkNet} {U : Ultrafilter ℕ} {p q : N.Modes} {x y : Plane}
  {F : ℝ → ℝ} {T C r : ℝ} {v : N.Vector}

variable {ε d : ℝ} {w : Band ε}

def screenMax (N : BulkNet) (r : ℝ) (w : Band ε) := localCost N.J w.C r*(98*N.J)

structure Screen (N : BulkNet) (r : ℝ) (w : Band ε) (d : ℝ) where
  hr : r ∈ Ioc (0:ℝ) 1
  hd : 0 < d
  f : ℝ → ℝ
  g : ℝ → ℝ
  L : ℝ
  P : ℝ
  split : SplitFn d (N.screenMax r w) f g
  lf : spectralLip f L
  lg : spectralLip g P

lemma Screen.exists (N : BulkNet) (hr : r ∈ Ioc (0:ℝ) 1) (w : Band ε) (hd : 0 < d) :
    Nonempty (Screen N r w d) := by
  have hj := N.jpos
  have hc := local_cost_pos hj w.fast.1 hr.1
  obtain ⟨f,g,hs⟩ := SplitFn.exists hd (show 0 < N.screenMax r w by unfold screenMax; positivity)
  obtain ⟨L,hl⟩ := hs.left.lipschitz
  obtain ⟨P,hp⟩ := hs.right.lipschitz
  exact ⟨⟨hr,hd,f,g,L,P,hs,hl,hp⟩⟩

lemma monitor_herm (N : BulkNet) (r : ℝ) (w : Band ε) (p : N.Modes) (i : ℕ) :
    IsSelfAdjoint (N.monitor r w p i) := watch_herm ..

lemma monitor_norm (hr : r ∈ Ioc (0:ℝ) 1) (w : Band ε) (p : N.Modes) (i : ℕ) :
    ‖N.monitor r w p i‖ ≤ N.screenMax r w := by
  rw [monitor,watch,spatial_forward (N.valid i)]
  exact spatial_norm (N.valid i) hr w.fast w.fast _

namespace Screen

variable (s : Screen N r w d)

def keep (p : N.Modes) : N.Family := fun i => calcR (N.monitor_herm r w p i) s.f
def drop (p : N.Modes) : N.Family := fun i => calcR (N.monitor_herm r w p i) s.g

lemma contract (p : N.Modes) (i : ℕ) : ‖s.keep p i‖ ≤ 1 ∧ ‖s.drop p i‖ ≤ 1 :=
  split_bound (N.monitor_herm r w p i) (monitor_norm s.hr w p i) s.split

lemma low (p : N.Modes) (i : ℕ) (u : (N.src i).E) :
    d*‖s.keep p i u‖^2 ≤ energy (N.monitor r w p i) (s.keep p i u) :=
  split_lo (N.monitor_herm r w p i) (monitor_norm s.hr w p i) s.split u

lemma high (p : N.Modes) (i : ℕ) {u : (N.src i).E} (hu : ‖u‖ ≤ 1) :
    energy (N.monitor r w p i) (s.drop p i u) ≤ 2*d := by
  refine (split_hi (N.monitor_herm r w p i) (monitor_norm s.hr w p i) s.split u).trans ?_
  have ht := (act_contract (s.contract p i).2 u).trans hu
  exact mul_le_of_le_one_right (by have := s.hd; positivity) (pow_le_one₀ (norm_nonneg _) ht)

def left (p : N.Modes) (v : N.Vector) : N.Vector := fun i => s.keep p i (v i)
def right (p : N.Modes) (v : N.Vector) : N.Vector := fun i => s.drop p i (v i)

lemma cold (p : N.Modes) (hU : (U : Filter ℕ) ≤ atTop) (hv : N.Cold U v) :
    N.Cold U (s.left p v) ∧ N.Cold U (s.right p v) := by
  let B := (s.L^2+s.P^2)*(2*r*quad (localCost N.J w.C r) N.J)/2
  have ht : Tendsto (fun i => energy (N.src i).K (v i) + B/side (N.src i).G)
      (U : Filter ℕ) (𝓝 0) := by
    simpa using hv.energy_zero.add ((tendsto_const_nhds (x:=B)).div_atTop (N.large.mono_left hU))
  have hb (i) : energy (N.src i).K (s.left p v i) + energy (N.src i).K (s.right p v i) ≤
      energy (N.src i).K (v i) + B/side (N.src i).G := by
    have hh := N.monitor_herm r w p i
    have hi := watch_double (N.valid i) s.hr w.fast w.speed (p i)
    have he := split_error hh (monitor_norm s.hr w p i) s.split (N.src i).K (v i) (hv.bound i)
    apply sub_le_iff_le_add'.mp
    refine (le_abs_self _).trans (he.trans ?_)
    refine le_trans (div_le_div_of_nonneg_right
      (add_le_add (s.lf.twice hh _) (s.lg.twice hh _)) (by norm_num)) ?_
    rw [← add_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)).trans_eq (by unfold B; ring)
  have hn (u : N.Vector) (i : ℕ) := (N.valid i).pos.2 (u i)
  exact ⟨⟨fun i => (act_contract (s.contract p i).1 _).trans (hv.bound i),
    squeeze_zero (hn _) (fun i => (le_add_of_nonneg_right (hn _ i)).trans (hb i)) ht⟩,
    ⟨fun i => (act_contract (s.contract p i).2 _).trans (hv.bound i),
    squeeze_zero (hn _) (fun i => (le_add_of_nonneg_left (hn _ i)).trans (hb i)) ht⟩⟩

end Screen
end BulkNet

end Holsm
