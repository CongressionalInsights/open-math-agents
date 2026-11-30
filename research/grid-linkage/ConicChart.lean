import ConicFactor
import CubicProjectiveGrid

namespace ConicChart
open CubicProjectiveGrid CubicExchange ConicSevenRoots
open scoped Matrix
abbrev Pairing := LinearMap.BilinForm ℝ V

private def synthesis (s p q : V) : V →ₗ[ℝ] V where
  toFun v := v 0 • s + v 1 • p + v 2 • q
  map_add' a b := by simp [add_smul]; abel
  map_smul' a v := by simp [smul_add, smul_smul]

/-- A nonsingular real conic with a specified real point admits a chart
whose infinite parameter represents that very point. F maps chart to original coordinates. -/
theorem normal_form (B : Pairing) (sym : ∀ x y, B x y = B y x)
    (nd : B.Nondegenerate) (p : V) (hp : p ≠ 0) (isNull : B p p = 0) :
    ∃ (F : V ≃ₗ[ℝ] V) (d : ℝ), d ≠ 0 ∧ F ![0,1,0] = p ∧
      ∀ v, B (F v) (F v) = d * (v 0 ^ 2 - v 1 * v 2) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, B p r ≠ 0 := by
    by_contra! h
    exact hp (nd.1 p h)
  let q := r - (B r r / (2 * B p r)) • p
  have pq : B p q ≠ 0 := by simpa [q,isNull] using hr
  have qq : B q q = 0 := by
    simp [q, map_sub, isNull, sym r p]
    field_simp
    ring
  let W := Submodule.span ℝ (↑({p,q} : Finset V) : Set V)
  have small : Module.finrank ℝ W ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({p,q} : Finset V)
    have n := Finset.card_insert_le p ({q} : Finset V)
    simpa only [W,Set.finrank] using h.trans (by simpa using n)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ W := by
    by_contra! h
    have eq : W = ⊤ := top_unique (fun v _ => h v)
    rw [eq] at small
    norm_num [V] at small
  let s := w - (B q w / B p q) • p - (B p w / B p q) • q
  have ps : B p s = 0 := by simp [s,isNull,pq]
  have qs : B q s = 0 := by simp [s,qq,sym q p,pq]
  have sn : s ≠ 0 := by
    intro hs
    have eq : w = (B q w / B p q) • p + (B p w / B p q) • q := by
      change w - _ - _ = 0 at hs
      have := sub_eq_zero.mp hs
      exact (sub_eq_iff_eq_add.mp this).trans (add_comm _ _)
    apply hw
    rw [eq]
    exact W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  have chart (t : ℝ) (ht : t ≠ 0) : Function.Injective (synthesis s p (t • q)) := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change v 0 • s + v 1 • p + v 2 • (t • q) = 0 at hv
    have h2 := congrArg (B p) hv
    have h1 := congrArg (B q) hv
    simp [ps,isNull,pq,ht] at h2
    simp [qs,qq,sym q p,pq] at h1
    simp [h1,h2,sn] at hv
    ext i
    fin_cases i
    · exact hv
    · exact h1
    · exact h2
  let G := LinearEquiv.ofInjectiveEndo _ (chart 1 one_ne_zero)
  have ss : B s s ≠ 0 := by
    intro h
    apply sn (nd.1 s _)
    intro v
    obtain ⟨a,rfl⟩ := G.surjective v
    change B s (a 0 • s + a 1 • p + a 2 • ((1:ℝ) • q)) = 0
    simp [h,sym s p,sym s q,ps,qs]
  let t := -(B s s)/(2*B p q)
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr ss) (mul_ne_zero (by norm_num) pq)
  refine ⟨LinearEquiv.ofInjectiveEndo _ (chart t ht), B s s, ss, ?_, ?_⟩
  · change (0:ℝ) • s + (1:ℝ) • p + (0:ℝ) • (t • q) = p
    simp
  · intro v
    change B (v 0 • s + v 1 • p + v 2 • (t • q)) _ = _
    change B _ (v 0 • s + v 1 • p + v 2 • (t • q)) = _
    simp [t, ps, qs, sym s p, sym s q, sym q p, isNull, qq]
    field_simp
    ring


private theorem eval_smul (h : Form) (a : ℝ) (v : V) :
    eval h (triple (a • v)) = a^3 * eval h (triple v) := by
  simp [eval, binary, linear, triple]
  ring

/-- The six anchors other than the chosen point have distinct finite
parameters. Transporting the cubic back gives a residual linear functional
in the original coordinates. -/
theorem seven_anchor_factor (B : Pairing) (sym : ∀ x y, B x y = B y x)
    (nd : B.Nondegenerate) (P : Fin 7 → V) (nonzero : P 0 ≠ 0)
    (apart : ∀ i j, i ≠ j → ∀ k : ℝ, P i ≠ k • P j)
    (onConic : ∀ i, B (P i) (P i) = 0) (h : Form)
    (roots : ∀ i, eval h (triple (P i)) = 0) :
    ∃ L : V →ₗ[ℝ] ℝ, ∀ v, eval h (triple v) = B v v * L v := by
  classical
  obtain ⟨F,d,hd,inf,quad⟩ := normal_form B sym nd (P 0) nonzero (onConic 0)
  let w (i : Fin 6) := F.symm (P i.succ)
  have fw (i : Fin 6) : F (w i) = P i.succ := F.apply_symm_apply _
  have rel (i : Fin 6) : w i 0 ^ 2 = w i 1 * w i 2 := by
    have eq := quad (w i)
    rw [fw, onConic] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left hd)
  have nz (i : Fin 6) : w i 2 ≠ 0 := by
    intro z
    have x := rel i
    rw [z,mul_zero] at x
    have hx : w i 0 = 0 := by nlinarith
    have hv : w i = w i 1 • ![0,1,0] := by
      ext j
      fin_cases j <;> simp [hx,z]
    apply apart i.succ 0 (Fin.succ_ne_zero i) (w i 1)
    conv_lhs => rw [← fw i, hv, map_smul, inf]
  let u (i : Fin 6) := w i 0 / w i 2
  let v (a : ℝ) : V := ![a,a^2,1]
  have repr' (i : Fin 6) : w i = w i 2 • v (u i) := by
    ext j
    fin_cases j <;> simp [v,u]
    all_goals field_simp [nz]
    all_goals nlinarith [rel i]
  have inj : Function.Injective u := by
    intro i j he
    by_contra ne
    have bad : P i.succ = (w i 2 / w j 2) • P j.succ := by
      rw [← fw i, ← fw j, ← map_smul]
      apply congrArg F
      calc
        w i = w i 2 • v (u j) := by rw [← he]; exact repr' i
        _ = (w i 2 / w j 2) • w j := by
          conv_rhs => arg 2; rw [repr' j]
          rw [smul_smul, div_mul_cancel₀ _ (nz j)]
    exact apart _ _ (fun hij => ne (Fin.succ_inj.mp hij)) _ bad
  let g := pullback h F.toLinearMap
  have ev (a : ℝ) : triple (v a) = point a 1 := by simp [triple,v,point]
  have finite (i : Fin 6) : eval g (point (u i) 1) = 0 := by
    have e := eval_pullback h F.toLinearMap (w i)
    change eval g (triple (w i)) = eval h (triple (F (w i))) at e
    rw [fw, roots] at e
    conv_lhs at e => rw [repr' i, eval_smul, ev]
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (nz i))
  have infinity : eval g (point 1 0) = 0 := by
    have e := eval_pullback h F.toLinearMap ![0,1,0]
    change eval g (triple ![0,1,0]) = eval h (triple (F ![0,1,0])) at e
    rw [inf,roots] at e
    simpa [triple,point] using e
  let S := Finset.univ.image u
  have zero : restriction g = 0 := by
    apply restriction_zero g S
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact finite i
    · right
      exact ⟨by simp [S, Finset.card_image_of_injective _ inj],infinity⟩
  let coord (i : Fin 3) : V →ₗ[ℝ] ℝ := LinearMap.proj i
  let l := g.xRow.z • coord 0 + g.mixed.x • coord 1 + g.xRow.y • coord 2
  refine ⟨d⁻¹ • (l.comp F.symm.toLinearMap), ?_⟩
  intro a
  obtain ⟨v,rfl⟩ := F.surjective a
  have eq := ConicFactor.factor_of_restriction_zero (RingHom.id ℝ) g zero (v 0) (v 1) (v 2)
  rw [← show eval g (triple v) = eval h (triple (F v)) from eval_pullback _ _ _,
    ← ConicFactor.form_eval, quad]
  simp [triple,l,coord] at eq ⊢
  rw [eq]
  field_simp

end ConicChart
