import RegularFace
import Family
import Physical

/-!
# Permuting the three alphabets and preserving the original cube IDs
-/

namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section

variable {A : Finset P} {k : ℕ} {L : Latin} {a : Diagram} {p q r : P}

def flipXY (L : Latin) : Latin where
  A := L.B
  B := L.A
  C := L.C
  T := (L.B ×ˢ (L.A ×ˢ L.C)).filter fun t => (t.2.1,t.1,t.2.2) ∈ L.T
  sub := filter_subset ..
  xy := fun _ _ _ _ h g => L.xy _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  xz := fun _ _ _ _ h g => L.yz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  yz := fun _ _ _ _ h g => L.xz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2

def flipXZ (L : Latin) : Latin where
  A := L.C
  B := L.B
  C := L.A
  T := (L.C ×ˢ (L.B ×ˢ L.A)).filter fun t => (t.2.2,t.2.1,t.1) ∈ L.T
  sub := filter_subset ..
  xy := fun _ _ _ _ h g => L.yz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  xz := fun _ _ _ _ h g => L.xz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  yz := fun _ _ _ _ h g => L.xy _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2

lemma toXY (h : (p,q,r) ∈ L.T) : (q,p,r) ∈ (flipXY L).T := by
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨j,mem_product.mpr ⟨i,l⟩⟩,h⟩

lemma toXZ (h : (p,q,r) ∈ L.T) : (r,q,p) ∈ (flipXZ L).T := by
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨l,mem_product.mpr ⟨j,i⟩⟩,h⟩

lemma validXY (h : Energy.Planar A k L) : Energy.Planar A k (flipXY L) := by
  refine ⟨h.cap,h.cols,h.rows,h.out,h.one.symm,h.three,h.two,?_⟩
  rintro ⟨q,p,r⟩ e
  have m : (p,q,r) ∈ L.T := (mem_filter.mp e).2
  change r ∈ line[ℝ,q,p]
  rw [Set.pair_comm]
  exact h.col _ m

lemma validXZ (h : Energy.Planar A k L) : Energy.Planar A k (flipXZ L) := by
  refine ⟨h.cap,h.out,h.cols,h.rows,h.three.symm,h.two.symm,h.one.symm,?_⟩
  rintro ⟨r,q,p⟩ e
  have m : (p,q,r) ∈ L.T := (mem_filter.mp e).2
  have n : r ≠ q := (h.valid _ m).1.ne (show (2:Fin 3) ≠ 1 by decide)
  have eq : line[ℝ,r,q] = line[ℝ,p,q] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (h.col _ m) (right_mem_affineSpan_pair ..) n
  change p ∈ line[ℝ,r,q]
  rw [eq]
  exact left_mem_affineSpan_pair ..

def Diagram.xy (a : Diagram) : Diagram :=
  ⟨a.q,a.p,a.r,a.x,a.z,a.t,a.u,a.b,a.d,a.w,a.v,a.h⟩

def Diagram.xz (a : Diagram) : Diagram :=
  ⟨a.r,a.q,a.p,a.b,a.d,a.h,a.z,a.w,a.u,a.x,a.t,a.v⟩

lemma Diagram.injXY : Function.Injective Diagram.xy :=
  (show Function.Involutive Diagram.xy from fun _ => rfl).injective

lemma Diagram.injXZ : Function.Injective Diagram.xz :=
  (show Function.Involutive Diagram.xz from fun _ => rfl).injective

lemma Fits.xy (h : Fits L a) : Fits (flipXY L) a.xy :=
  ⟨toXY h.near₀,toXY h.far₀,toXY h.near₂,toXY h.far₂,
    toXY h.near₁,toXY h.far₁,toXY h.near₃,toXY h.far₃⟩

lemma Fits.xz (h : Fits L a) : Fits (flipXZ L) a.xz :=
  ⟨toXZ h.near₀,toXZ h.near₂,toXZ h.near₁,toXZ h.near₃,
    toXZ h.far₀,toXZ h.far₂,toXZ h.far₁,toXZ h.far₃⟩

theorem rotate (H : Energy.Planar A k L) (i : Fin 8) :
    ∃ (M : Latin) (f : Diagram → Diagram), Energy.Planar A k M ∧ Function.Injective f ∧
      (∀ a, Fits L a → Fits M (f a)) ∧ ∀ a, (f a).p = a.point i := by
  fin_cases i
  · exact ⟨L,id,H,Function.injective_id,fun _ h => h,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY,fun _ h => h.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXZ H,Diagram.injXZ,fun _ h => h.xz,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp Diagram.injI,fun _ h => h.switchI.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp Diagram.injK,fun _ h => h.switchK.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp (Diagram.injI.comp Diagram.injK),
      fun _ h => h.switchK.switchI.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXZ H,Diagram.injXZ.comp Diagram.injI,fun _ h => h.switchI.xz,fun _ => rfl⟩
  exact ⟨_,_,H,Diagram.injK,fun _ h => h.switchK,fun _ => rfl⟩

lemma valid_all (H : Energy.Planar A k L) : Belongs A L := by
  intro p q r m
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub m
  exact ⟨H.rows i,H.cols j,H.out l⟩

lemma valid_lines (H : Energy.Planar A k L) : straight L := by
  intro p q r m
  obtain ⟨s,e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (H.col _ m)
  change AffineMap.lineMap p q s = r at e
  rw [← e]
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,wedge,Prod.fst_sub,
    Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

end
end OrchardRoots.Web

#print axioms OrchardRoots.Web.rotate
