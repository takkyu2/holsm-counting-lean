module

public import Holsm.SpinCount

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Classical

namespace Holsm

namespace Spin

variable {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
variable {A : Model σ ι} {p p' : Period} {J M : ℝ}
variable {D D' T : ℝ} {X Y : ℕ → Torus A}

lemma regular_sequence (A : Model σ ι) : ∃ D, ∃ X : ℕ → Torus A, Growing X D := by
  obtain ⟨J,_,h⟩ := bounds_exist A 0
  obtain ⟨P,hp,hl⟩ := squares h
  have hd (i) : Set.InjOn (P i).q ↑A.S := by
    intro u hu v hv he
    exact (hp i).room.space.injective he (by
      linarith [h.support ⟨u,hu⟩,h.support ⟨v,hv⟩,h.pos])
  exact ⟨J,fun i => ⟨P i,hd i⟩,h.pos,hl,Eventually.of_forall fun i => (hp i).space⟩

lemma Growing.mono (a : Growing X D) (hd : D ≤ D') : Growing X D' :=
  ⟨a.pos.trans_le hd,a.size,a.shape.mono fun _ h => h.mono
    (div_le_div_of_nonneg_left (side_pos _).le a.pos hd)⟩

lemma Growing.regular (a : Growing X D) (hg : Bounds A J) (hd : D ≤ J) :
    ∀ᶠ i in atTop, Regular A (X i).p J := by
  filter_upwards [(a.mono hd).shape,(a.size.atTop_div_const hg.pos).eventually
    (eventually_ge_atTop (8*J))] with i hn hl
  exact ⟨hg,hn,hl⟩

def alternate (X Y : ℕ → Torus A) (i : ℕ) := if i % 2 = 0 then X (i/2) else Y (i/2)

lemma Growing.alternate (a : Growing X D) (b : Growing Y D') :
    Growing (alternate X Y) (max D D') := by
  have hh : Tendsto (fun i : ℕ => i/2) atTop atTop :=
    tendsto_atTop.mpr fun n => (eventually_ge_atTop (2*n)).mono fun i hi => by omega
  refine ⟨lt_max_of_lt_left a.pos,?_,?_⟩
  · refine tendsto_atTop.mpr fun x => ?_
    filter_upwards [(a.size.comp hh).eventually (eventually_ge_atTop x),
      (b.size.comp hh).eventually (eventually_ge_atTop x)] with i hi hj
    by_cases hx : i % 2 = 0
    · rw [show Spin.alternate X Y i = X (i/2) by simp [Spin.alternate,hx]]; exact hi
    · rw [show Spin.alternate X Y i = Y (i/2) by simp [Spin.alternate,hx]]; exact hj
  · filter_upwards [hh.eventually (a.mono (le_max_left D D')).shape,
      hh.eventually (b.mono (le_max_right D D')).shape] with i hi hj
    by_cases hx : i % 2 = 0
    · rw [show Spin.alternate X Y i = X (i/2) by simp [Spin.alternate,hx]]; exact hi
    · rw [show Spin.alternate X Y i = Y (i/2) by simp [Spin.alternate,hx]]; exact hj

section
variable [Nonempty σ]

lemma Torus.physical_pressure (X : Torus A) {a : Room A X.p J} (m : a.box.Physical M)
    (ht : 0 ≤ T) : X.pressure T = Holsm.pressure m a.bottom T := by
  rcases ht.eq_or_lt with h|h
  · subst T
    rw [Holsm.pressure_zero,Torus.pressure,ite_eq_left rfl,X.bottom a]
  · rw [Holsm.pressure_at m _ h,X.pressure_eq m h]

theorem Growing.exists_limit (a : Growing X D) (ht : 0 ≤ T) :
    ∃ L, Tendsto (fun i => (X i).pressure T) atTop (𝓝 L) := by
  obtain ⟨J,hd,h⟩ := bounds_exist A D
  obtain ⟨M,m⟩ := h.controls
  obtain ⟨n,hn⟩ := eventually_atTop.mp (a.regular h hd)
  let P := fun i => (X (i+n)).p
  have g (i) : Regular A (P i) J := hn _ (Nat.le_add_left n i)
  obtain ⟨_,hg⟩ := tiled g (a.size.comp (tendsto_add_atTop_nat n))
  have hh := hg.exists_pressure (fun i => m.finite (g i)) ht
  refine ⟨_,(tendsto_add_atTop_iff_nat n).mp (hh.congr' (Eventually.of_forall fun i => ?_))⟩
  exact ((X (i+n)).physical_pressure (m.finite (g i)) ht).symm

/-- Interleaving tilted periods proves uniqueness across shape bounds. -/
lemma Growing.same_limit (a : Growing X D) (b : Growing Y D') (ht : 0 ≤ T) {L : ℝ}
    (h : Tendsto (fun i => (X i).pressure T) atTop (𝓝 L)) :
    Tendsto (fun i => (Y i).pressure T) atTop (𝓝 L) := by
  obtain ⟨L',h'⟩ := (a.alternate b).exists_limit ht
  have hx := h'.comp (tendsto_atTop_mono (f:=id) (g:=fun i => 2*i) (fun i => by
    change i ≤ 2*i; omega) tendsto_id)
  have hy := h'.comp (tendsto_atTop_mono (f:=id) (g:=fun i => 2*i+1) (fun i => by
    change i ≤ 2*i+1; omega) tendsto_id)
  have he : L = L' := tendsto_nhds_unique h (by
    simpa only [Function.comp_def,Spin.alternate,Nat.mul_mod_right,ite_true,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hx)
  rw [he]
  simpa [Function.comp_def,Spin.alternate,Nat.mul_add_mod,Nat.mul_add_div] using hy

end

/-- A common equilibrium pressure exists independently of any optical hypothesis. -/
theorem equilibrium [Nonempty σ] (A : Model σ ι) :
    ∃ P : ℝ → ℝ, ∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
      Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T)) := by
  obtain ⟨D,X,hX⟩ := regular_sequence A
  refine ⟨fun T => limsup (fun i => (X i).pressure T) atTop,fun _ _ hY T hT => ?_⟩
  obtain ⟨L,hL⟩ := hX.exists_limit hT
  dsimp only
  rw [hL.limsup_eq]
  exact hX.same_limit hY hT hL

variable [Nonempty σ]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {r : Representation σ F}

/-- The T^4 bound for the unshifted grand-canonical pressure, at fixed
chemical potential already incorporated in the local matrix. -/
theorem pressure (h : r.minimum A) (hb : r.metallic A) :
    ∃ P : ℝ → ℝ,
      (∀ D : ℝ, ∀ X : ℕ → Torus A, Growing X D → ∀ T ≥ (0:ℝ),
        Tendsto (fun i => (X i).pressure T) atTop (𝓝 (P T))) ∧
      ∃ c T₀ : ℝ, 0 < c ∧ 0 < T₀ ∧ ∀ T ∈ Ioc (0:ℝ) T₀, c*T^4 ≤ P T-P 0 := by
  obtain ⟨P,hP⟩ := equilibrium A
  obtain ⟨D,X,hX⟩ := regular_sequence A
  obtain ⟨c,B,T₀,hc,_,ht,he⟩ := finite_pressure h hb hX.pos
  refine ⟨P,hP,c,T₀,hc,ht,fun T hT => ?_⟩
  apply ge_of_tendsto ((hP D X hX T hT.1.le).sub (hP D X hX 0 le_rfl))
  have hp := hT.1
  filter_upwards [hX.shape,hX.size.eventually (eventually_ge_atTop (B/T^4))] with i hi hl
  exact he (X i) hi _ hT ((div_le_iff₀ (by positivity)).mp hl)

end Spin

end Holsm
