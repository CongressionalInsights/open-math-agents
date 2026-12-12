import BlockLog

/-!
# A uniform bound on the contribution from any one row
-/

namespace OrchardRoots.Balance
open Finset
open scoped Classical
noncomputable section

variable {P R : Type} [Fintype P] [Fintype R] {d : ℕ}
variable {f : P → R → Vector2} {home : R → P} {w : R → ℝ}

def owned (home : R → P) (p : P) := univ.filter fun r => home r = p

def Frame (d : ℕ) (home : R → P) (f : P → R → Vector2) :=
  2 ≤ d ∧ ∀ p, d ≤ (owned home p).card ∧ Spans (f p) (owned home p)

def potential (d : ℕ) (f : P → R → Vector2) (w : R → ℝ) :=
  (∑ p, Real.log (mass (f p) w)) - 2/(d:ℝ)*∑ r, Real.log (w r)

omit [Fintype P] in
lemma Frame.pos (a : Frame d home f) (g : good w) (p : P) : 0 < mass (f p) w :=
  Balance.pos (a.2 p).2 (a.1.trans (a.2 p).1) g

lemma Frame.minimum (a : Frame d home f) (ε : ℝ) (ep : 0 < ε) :
    ∃ w : R → ℝ, good w ∧ ∀ v, good v → potential d f w < potential d f v + ε := by
  let S := (potential d f) '' {w | good w}
  have sne : S.Nonempty := ⟨_,fun _ => 1,fun _ => ⟨zero_lt_one,le_rfl⟩,rfl⟩
  choose c bound using (fun p => lower (a.2 p).2 a.1 (a.2 p).1)
  have bdd : BddBelow S := by
    refine ⟨∑ p, c p,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    have h := sum_le_sum (s := univ) (fun p _ => bound p u hu)
    rw [sum_add_distrib,← mul_sum] at h
    unfold owned at h
    erw [sum_fiberwise univ home (fun t => Real.log (u t))] at h
    exact le_sub_iff_add_le.mpr h
  obtain ⟨_,⟨u,hu,rfl⟩,h⟩ := exists_lt_of_csInf_lt sne (lt_add_of_pos_right (sInf S) ep)
  exact ⟨u,hu,fun v g => h.trans_le (add_le_add_left (csInf_le bdd ⟨v,g,rfl⟩) ε)⟩

omit [Fintype P] in
lemma change_log (g : good w) (t : R) :
    (∑ r, Real.log (reduce w t r)) = (∑ r, Real.log (w r)) - Real.log 2 := by
  have e (r : R) : Real.log (reduce w t r) = Real.log (w r) -
      (if r = t then Real.log 2 else 0) := by
    unfold reduce
    split
    · exact Real.log_div (g r).1.ne' (by norm_num)
    simp
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,if_true]

omit [Fintype P] in
lemma Frame.change (a : Frame d home f) (g : good w) (t : R) (p : P) :
    (loss (f p) w t / mass (f p) w)/2 ≤
      Real.log (mass (f p) w) - Real.log (mass (f p) (reduce w t)) := by
  have h := a.pos g p
  have j := a.pos (allowed g t) p
  have b := Real.log_le_sub_one_of_pos (div_pos j h)
  rw [Real.log_div j.ne' h.ne',halve,sub_div,div_self h.ne',div_right_comm] at b
  rw [halve]
  linarith only [b]

theorem weights (a : Frame d home f) : ∃ w : R → ℝ, good w ∧
    ∀ r, (∑ p, loss (f p) w r / mass (f p) w) ≤ 6/(d:ℝ) := by
  have dp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from (Nat.zero_lt_succ _).trans_le a.1)
  obtain ⟨w,g,top⟩ := a.minimum (1/(d:ℝ)) (by positivity)
  refine ⟨w,g,?_⟩
  intro r
  have z := top _ (allowed g r)
  unfold potential at z
  rw [change_log g] at z
  have e := sum_le_sum (s := univ) (fun p _ => a.change g r p)
  rw [← sum_div,sum_sub_distrib] at e
  have q := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have y := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2/(d:ℝ))
  have id : 6/(d:ℝ) = 2*(2/(d:ℝ)) + 2*(1/(d:ℝ)) := by ring
  linarith only [id,e,y,z]

end
end OrchardRoots.Balance

#print axioms OrchardRoots.Balance.weights
