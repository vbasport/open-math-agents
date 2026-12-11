import ObtuseSteepCapCharts
import ObtuseSourceWordSpread
import ObtuseCapLandingSpread

namespace OMA.S_mo_286155.ObtuseCapAngularBudget

open ObtuseFiniteAngularSurvival ObtuseReturnBranchDomain
open MirrorReflectingWordSpread MirrorWordUnfold MirrorTipConventions MirrorEndpointEvents

theorem unfold_interior_with_separation {n : ℕ} {ms : Fin n → Mirror} {δ E : ℝ}
    (denom : 0<2*(1+E))
    (gap : ∀ i j, i≠j → ∀ p∈(ms i).closedSegment, ∀ q∈(ms j).closedSegment,
      δ≤MirrorSeparation.distance p q)
    {word : List (Fin n)} {r b : Ray} (path : Follows ms word r b)
    (energy : dot r.direction r.direction=E) (onMirror : ∃ j, r.origin∈(ms j).closedSegment) :
    ∃ T : ℝ, (word.length:ℝ)*(δ/(2*(1+E)))≤T ∧
      wordPoint (word.map ms) b.origin=advance r.origin r.direction T := by
  induction path with
  | nil => exact ⟨0,by simp,by simp [wordPoint,advance]⟩
  | @hit i t rest r b first tail ih =>
    obtain ⟨j,member⟩ := onMirror
    have contact := closed_contact_of_hit first.1
    obtain ⟨T,bound,arrival⟩ := ih
      ((ObtuseReturnPressure.conserve_motion (ms i) r.direction).trans energy)
      ⟨i,contact.2.1⟩
    refine ⟨t+T,?_,?_⟩
    · have step := separated_flight_time denom gap energy member contact
      simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul]
      linarith only [step,bound]
    · rw [List.map_cons,wordPoint,arrival,ObtuseTwoGlue.image_advance]
      change advance (ObtuseTwoGlue.image (ms i) (advance r.origin r.direction t))
        (reflected (ms i) (reflected (ms i) r.direction)) T=_
      rw [ObtuseTwoGlue.image_fixes_closed (ms i) _ contact.2.1,mirror_involution]
      apply Prod.ext <;> dsimp only [advance] <;> ring

theorem final_in_mirror {n : ℕ} {ms : Fin n → Mirror}
    {w : List (Fin n)} {r b : Ray} (path : Follows ms w r b) (nonempty : w≠[]) :
    ∃ i, b.origin∈(ms i).closedSegment := by
  induction path with
  | nil => exact (nonempty rfl).elim
  | @hit i t rest r b first tail ih =>
    by_cases empty : rest=[]
    · subst rest
      cases tail
      exact ⟨i,(closed_contact_of_hit first.1).2.1⟩
    · exact ih empty

/-- The terminal mirror segment in the straight-line unfolding of a word. -/
def terminalCopy {n : ℕ} (ms : Fin n → Mirror) (w : List (Fin n)) (i : Fin n) : Set Point :=
  wordPoint (w.map ms) '' (ms i).closedSegment

/-- All rays reaching the same unfolded terminal segment are confined
to a slope range of width at most a layout constant divided by the
reflection count, even with different words and starting positions. -/
theorem cap_terminal_copy_slope_width {n : ℕ} (ms : Fin n → Mirror)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (M : ℝ) (Mnonneg : 0≤M) :
    ∃ C>0, ∀ {cap i j : Fin n} {H u v J L : ℝ} {w z : List (Fin n)} {a b : Ray},
      a.origin∈(ms i).closedSegment → b.origin∈(ms j).closedSegment →
      terminalCopy ms w i=terminalCopy ms z j →
      (downwardRay H u J).origin∈(ms cap).closedSegment →
      (downwardRay H v L).origin∈(ms cap).closedSegment →
      |u|≤M → |v|≤M →
      Follows ms w (downwardRay H u J) a →
      Follows ms z (downwardRay H v L) b →
      (w.length:ℝ)*|u-v|≤C := by
  obtain ⟨δ,positive,gap⟩ := MirrorSeparation.finite_gap_of_disjoint ms apart
  obtain ⟨R,Rpositive,box⟩ := UnboundedCell.closed_mirror_box ms (0,0)
  let c := δ/(2*(2+M*M))
  have basePos : 0<2*(2+M*M) := by positivity
  have cPos : 0<c := div_pos positive basePos
  refine ⟨(1+6*R+4*R*M)/c,div_pos (by positivity) cPos,?_⟩
  intro cap i j H u v J L w z a b hitA hitB sameCopy startU startV uBound vBound first second
  let r := downwardRay H u J
  let s := downwardRay H v L
  have uSq : u*u≤M*M := by
    have sq := (sq_le_sq₀ (abs_nonneg u) Mnonneg).mpr uBound
    rw [sq_abs] at sq
    nlinarith only [sq]
  have uEnergy : dot r.direction r.direction=u*u+1 := by simp [r,downwardRay,dot]
  have vEnergy : dot s.direction s.direction=v*v+1 := by simp [s,downwardRay,dot]
  have uPos : 0<2*(1+(u*u+1)) := by nlinarith only [sq_nonneg u]
  have vPos : 0<2*(1+(v*v+1)) := by nlinarith only [sq_nonneg v]
  obtain ⟨T,tCost,x⟩ := unfold_interior_with_separation uPos gap first uEnergy ⟨cap,startU⟩
  obtain ⟨S,_,y⟩ := unfold_interior_with_separation vPos gap second vEnergy ⟨cap,startV⟩
  have tMin : (w.length:ℝ)*c≤T := (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left positive.le uPos (by linarith only [uSq])) (by positivity)).trans tCost
  have tNonneg : 0≤T := (mul_nonneg (by positivity) cPos.le).trans tMin
  have mappedSecond : wordPoint (z.map ms) b.origin∈terminalCopy ms w i :=
    sameCopy.symm ▸ Set.mem_image_of_mem (wordPoint (z.map ms)) hitB
  obtain ⟨bCopy,hitCopy,imageCopy⟩ := mappedSecond
  have aBox := box i _ hitA
  have bBox := box i _ hitCopy
  have rBox := box cap _ startU
  have sBox := box cap _ startV
  simp only [sub_zero] at aBox bBox rBox sBox
  let d : Point := (a.origin.1-bCopy.1,a.origin.2-bCopy.2)
  let W := w.map ms
  let D : Point := ((wordPoint W a.origin).1-(wordPoint (z.map ms) b.origin).1,
    (wordPoint W a.origin).2-(wordPoint (z.map ms) b.origin).2)
  have d₁ : |d.1|≤2*R := (abs_sub _ _).trans (by linarith only [aBox.1,bBox.1])
  have d₂ : |d.2|≤2*R := (abs_sub _ _).trans (by linarith only [aBox.2,bBox.2])
  have linear : D=(wordLinear W).apply d := by
    dsimp only [D]
    rw [←imageCopy,word_affine W a.origin,word_affine W bCopy]
    apply Prod.ext <;> dsimp [d,advance,Orthogonal.apply] <;> ring
  have estimates := ObtuseSourceWordSpread.unfolded_linear_component_bounds W d
  rw [←linear] at estimates
  have dX : |D.1|≤4*R := estimates.1.trans (by linarith only [d₁,d₂])
  have dY : |D.2|≤4*R := estimates.2.trans (by linarith only [d₁,d₂])
  have originX : |r.origin.1-s.origin.1|≤2*R :=
    (abs_sub _ _).trans (by linarith only [rBox.1,sBox.1])
  have residual : T*(u-v)=D.1-(r.origin.1-s.origin.1)+D.2*v := by
    dsimp only [D,W]
    rw [x,y]
    dsimp [r,s,downwardRay,advance]
    ring
  have verticalTerm : |D.2*v|≤4*R*M := by
    rw [abs_mul]
    exact mul_le_mul dY vBound (abs_nonneg _) (by positivity)
  have travel : T*|u-v|≤1+6*R+4*R*M := by
    rw [←abs_of_nonneg tNonneg,←abs_mul,residual]
    have bound := (abs_add_le (D.1-(r.origin.1-s.origin.1)) (D.2*v)).trans
      (add_le_add_left (abs_sub D.1 (r.origin.1-s.origin.1)) _)
    linarith only [bound,dX,originX,verticalTerm]
  apply (le_div_iff₀ cPos).mpr
  simpa only [mul_assoc,mul_comm c |u-v|] using
    (mul_le_mul_of_nonneg_right tMin (abs_nonneg (u-v))).trans travel

#print axioms unfold_interior_with_separation
#print axioms final_in_mirror
#print axioms cap_terminal_copy_slope_width

/-- A depth with too few terminal mirror copies to cover an entire slope
interval forces a finite angular gap. The test takes the closure,
so missing slopes have an open neighborhood of finite escape. -/
theorem cap_finite_gap_of_copy_budget {n : ℕ} (ms : Fin n → Mirror)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (M : ℝ) (Mnonneg : 0≤M) :
    ∃ C>0, ∀ (cap : Fin n) (H : ℝ) {lo hi : ℝ}, lo<hi →
      (∀ u∈Set.Ioo lo hi, |u|≤M) →
      ∀ (depth : ℕ), 0<depth → ∀ (copies : Finset (Set Point)),
      (∀ u∈Set.Ioo lo hi, ∀ J w b i, w.length=depth →
        (downwardRay H u J).origin∈(ms cap).closedSegment →
        Follows ms w (downwardRay H u J) b →
        b.origin∈(ms i).closedSegment → terminalCopy ms w i∈copies) →
      C*(copies.card:ℝ)<(depth:ℝ)*(hi-lo) →
      ∃ u∈Set.Ioo lo hi, u∉closure (downwardPrefixSlopes ms (ms cap) H depth) := by
  classical
  obtain ⟨C,positive,width⟩ := cap_terminal_copy_slope_width ms apart M Mnonneg
  refine ⟨C,positive,?_⟩
  intro cap H lo hi ordered band depth depthPos copies catalogue budget
  have scale : 0<(depth:ℝ) := Nat.cast_pos.mpr depthPos
  let radius := C/(depth:ℝ)
  have radiusNonneg : 0≤radius := (div_pos positive scale).le
  let S (image : Set Point) : Set ℝ := {u | u∈Set.Ioo lo hi ∧
    ∃ (w : List (Fin n)) (J : ℝ) (b : Ray) (i : Fin n),
      w.length=depth ∧ (downwardRay H u J).origin∈(ms cap).closedSegment ∧
      Follows ms w (downwardRay H u J) b ∧ b.origin∈(ms i).closedSegment ∧
      terminalCopy ms w i=image}
  have lower (image : Set Point) : BddBelow (S image) := ⟨lo,fun _ member => member.1.1.le⟩
  have upper (image : Set Point) : BddAbove (S image) := ⟨hi,fun _ member => member.1.2.le⟩
  let cut (image : Set Point) : Point :=
    if (S image).Nonempty then (sInf (S image),sSup (S image)) else (0,0)
  have inCut {image : Set Point} {u : ℝ} (member : u∈S image) : u∈Set.Icc (cut image).1 (cut image).2 := by
    rw [show cut image=(sInf (S image),sSup (S image)) from if_pos ⟨u,member⟩]
    exact ⟨csInf_le (lower image) member,le_csSup (upper image) member⟩
  have cutBounds (image : Set Point) : (cut image).1≤(cut image).2 ∧
      (cut image).2-(cut image).1≤radius := by
    by_cases someSlope : (S image).Nonempty
    · have narrow (u v : ℝ) (memberU : u∈S image) (memberV : v∈S image) : v-u≤radius := by
        obtain ⟨uBand,w,J,a,i,length,atJ,first,hitA,copyA⟩ := memberU
        obtain ⟨vBand,z,L,b,j,_,atL,second,hitB,copyB⟩ := memberV
        have bound := width hitA hitB (copyA.trans copyB.symm) atJ atL
          (band u uBand) (band v vBand) first second
        rw [length] at bound
        have absBound : |u-v|≤radius := (le_div_iff₀ scale).mpr (by simpa only [mul_comm] using bound)
        simpa only [neg_sub] using (neg_le_abs (u-v)).trans absBound
      have top (u : ℝ) (member : u∈S image) : sSup (S image)≤u+radius :=
        csSup_le someSlope (fun v other => by linarith only [narrow u v member other])
      have bottom : sSup (S image)-radius≤sInf (S image) :=
        le_csInf someSlope (fun u member => by linarith only [top u member])
      obtain ⟨u,member⟩ := someSlope
      exact ⟨(inCut member).1.trans (inCut member).2,by
        simp only [cut,if_pos (show (S image).Nonempty from ⟨u,member⟩)]
        linarith only [bottom]⟩
    · simpa only [cut,if_neg someSlope,sub_zero,le_refl,true_and] using radiusNonneg
  let covered := ⋃ image∈copies, Set.Icc (cut image).1 (cut image).2
  have closed : IsClosed covered := isClosed_biUnion_finset fun _ _ => isClosed_Icc
  have incl : Set.Ioo lo hi ∩ downwardPrefixSlopes ms (ms cap) H depth ⊆ covered := by
    rintro u ⟨member,J,initial,w,b,length,path⟩
    have nonempty : w≠[] := by
      intro empty
      simp [empty] at length
      omega
    obtain ⟨i,terminal⟩ := final_in_mirror path nonempty
    exact Set.mem_biUnion (catalogue u member J w b i length initial path terminal)
      (inCut (show u∈S (terminalCopy ms w i) from ⟨member,w,J,b,i,length,initial,path,terminal,rfl⟩))
  by_contra! full
  have allCovered (u : ℝ) (left : lo<u) (right : u<hi) :
      ∃ p∈copies.toList.map cut, p.1≤u ∧ u≤p.2 := by
    have inInterval : u∈Set.Ioo lo hi := ⟨left,right⟩
    have member := closure_minimal incl closed
      (isOpen_Ioo.inter_closure ⟨inInterval,full u inInterval⟩)
    obtain ⟨w,listMember,atCut⟩ := Set.mem_iUnion₂.mp member
    exact ⟨cut w,List.mem_map.mpr ⟨w,Finset.mem_toList.mpr listMember,rfl⟩,atCut⟩
  have needed := ObtuseCapLandingSpread.interval_cover_length (copies.toList.map cut) ordered
    (by
      intro p member
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp member
      exact (cutBounds w).1) allCovered
  rw [List.map_map] at needed
  have sumBound := List.sum_le_sum (l := copies.toList) (f := fun w => (cut w).2-(cut w).1)
    (g := fun _ => radius) (fun w _ => (cutBounds w).2)
  have bounded := needed.trans sumBound
  simp only [List.map_const',List.sum_replicate,Finset.length_toList,nsmul_eq_mul] at bounded
  have strict : (copies.card:ℝ)*radius<hi-lo := by
    dsimp only [radius]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ scale).mpr
    simpa only [mul_comm] using budget
  exact strict.not_ge bounded

#print axioms cap_finite_gap_of_copy_budget

open MirrorInteriorLeg MirrorEnclosingSquare

/-- A reflecting-tip trap would require at least linear growth of
the number of distinct surviving terminal copies in one fixed open cap band.
The same band has to meet the bound at every positive depth. -/
theorem reflecting_trap_forces_linear_cap_copy_growth {ms : Fin 4 → Mirror} {p q H K : ℝ}
    (geo : Layout ms p q H K) (ordered : p<q) (lower : 0≤H)
    {R : ℝ} (positive : 0<R)
    (contained : ∀ i z, z∈(ms i).closedSegment → InsideSquare R z)
    (apart : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    {source : Point} (inside : InsideSquare R source) (outside : ∀ i, source∉(ms i).closedSegment)
    (trapped : ∀ v : Point, v≠(0,0) → ¬EscapesWithReflectingTips ms ⟨source,v⟩) :
    ∃ (cap : Fin 4) (h lo hi C : ℝ), ((cap=2 ∧ h=H) ∨ (cap=3 ∧ h=K)) ∧
      lo<hi ∧ 0<C ∧ ∀ (depth : ℕ), 0<depth → ∀ (copies : Finset (Set Point)),
        (∀ u∈Set.Ioo lo hi, ∀ J w b i, w.length=depth →
          (downwardRay h u J).origin∈(ms cap).closedSegment →
          Follows ms w (downwardRay h u J) b →
          b.origin∈(ms i).closedSegment → terminalCopy ms w i∈copies) →
        (depth:ℝ)*(hi-lo)≤C*(copies.card:ℝ) := by
  have denseBand : ∃ (cap : Fin 4) (h lo hi : ℝ), ((cap=2 ∧ h=H) ∨ (cap=3 ∧ h=K)) ∧
      lo<hi ∧ ∀ (depth : ℕ), Set.Ioo lo hi ⊆ closure (downwardPrefixSlopes ms (ms cap) h depth) := by
    by_contra! lacks
    have gap (cap : Fin 4) (h : ℝ) (onCap : (cap=2 ∧ h=H) ∨ (cap=3 ∧ h=K))
        (a b : ℝ) (wide : a<b) :
        ∃ (depth : ℕ) (u : ℝ), u∈Set.Ioo a b ∧
          u∉closure (downwardPrefixSlopes ms (ms cap) h depth) := by
      obtain ⟨depth,notSubset⟩ := lacks cap h a b onCap wide
      refine ⟨depth,?_⟩
      by_contra! covers
      exact notSubset (fun u member => covers u member)
    obtain ⟨v,moving,escape,_⟩ := ObtuseSteepCapCharts.escape_of_finite_gaps_on_physical_caps
      geo ordered lower positive contained apart inside outside gap
    exact trapped v moving escape
  obtain ⟨cap,h,lo,hi,onCap,wide,full⟩ := denseBand
  let M := |lo|+|hi|
  have mNonneg : 0≤M := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have bounded (u : ℝ) (member : u∈Set.Ioo lo hi) : |u|≤M := by
    apply abs_le.mpr
    exact ⟨by linarith only [member.1,neg_abs_le lo,abs_nonneg hi],
      by linarith only [member.2,le_abs_self hi,abs_nonneg lo]⟩
  obtain ⟨C,cPositive,findGap⟩ := cap_finite_gap_of_copy_budget ms apart M mNonneg
  refine ⟨cap,h,lo,hi,C,onCap,wide,cPositive,?_⟩
  intro depth dPositive copies catalogue
  by_contra! smaller
  obtain ⟨u,member,missing⟩ := findGap cap h wide bounded depth dPositive copies catalogue smaller
  exact missing (full depth member)

#print axioms reflecting_trap_forces_linear_cap_copy_growth

end OMA.S_mo_286155.ObtuseCapAngularBudget
