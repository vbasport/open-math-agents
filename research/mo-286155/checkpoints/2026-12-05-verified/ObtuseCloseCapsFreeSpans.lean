import ObtuseDeepNumericBox
import ObtuseDeepShortLeft

namespace OMA.S_mo_286155.ObtuseCloseCapsFreeSpans

open MirrorEndpointPerturbation MirrorEndpointEvents MirrorEscapeStability MirrorTipConventions
open MirrorInteriorLeg MirrorWordAvoidance ObtuseWedgePhase TrapezoidBase
open ObtuseDirectTipAim
open ObtuseApexEscapeFan (height_range)
open ObtuseDirectTipEscape (tilted_closed)
open MirrorBelowExtension ObtuseDeepNumericBox ObtuseDeepShortLeft
open ReflectingBranchCertificate (Face Bounds)
open ObtuseDeepTraceExample (ranges)

/-- No lower or upper horizontal span, and no left-mirror extent, needs
to be prescribed in this close-cap family. The right mirror stays at
or above height one hundredth. -/
theorem common_escape_interval_with_free_left_and_horizontal_spans {ms : Fin 4 → Mirror} {K : ℝ}
    (geo : Layout ms (-9) 8 1 K) (small : K≤1+1/1000000)
    (rightAbove : ∀ z∈(ms 1).closedSegment, (1/100:ℝ)≤z.2)
    (disjoint : ∀ i j, i≠j → Disjoint (ms i).closedSegment (ms j).closedSegment)
    (p : Point) (x : |p.1-(686/125:ℝ)|≤1/200000) (y : |p.2-(49/50:ℝ)|≤1/200000) :
    ∃ h s : ℝ, h≠0 ∧ HoldsNear s (fun v =>
      EscapesWithReflectingTips ms ⟨p,(h,h*v)⟩ ∧ Escapes ms ⟨p,(h,h*v)⟩) := by
  obtain ⟨xlo,xhi⟩ := abs_le.mp x
  obtain ⟨ylo,yhi⟩ := abs_le.mp y
  have xPositive : 0≤p.1 := by linarith only [xlo]
  have tall : (4/5:ℝ)<p.2 := by linarith only [ylo]
  have leftSide : (-9)*p.2<p.1 := by linarith only [xlo,ylo]
  have rightSide : p.1<8*p.2 := by linarith only [xhi,ylo]
  have lower : p.2<1 := by linarith only [yhi]
  have margin : ((8:ℝ)*8-1)*p.2≤2*8*p.1 := by linarith only [xlo,yhi]
  have outside (j : Fin 4) : p∉(ms j).closedSegment := by
    intro on
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact (sub_pos.mpr leftSide).ne' (side_at_closed_point geo.left on)
    · exact (sub_neg.mpr rightSide).ne (side_at_closed_point geo.right on)
    · exact lower.ne (level_at_closed_point geo.near on)
    · exact (lower.trans geo.heights).ne (level_at_closed_point geo.far on)
  by_cases gap : ∃ z : ℝ, 0<z ∧ z≤4/5 ∧ ((-9)*z,z)∉(ms 0).closedSegment
  · obtain ⟨z,positive,low,miss⟩ := gap
    obtain ⟨s,near⟩ := common_interval_of_missing_left_any_right geo (by norm_num) (by norm_num)
      xPositive leftSide rightSide lower positive (low.trans_lt tall) margin outside disjoint miss
    exact ⟨-1,s,by norm_num,by simpa only [neg_one_mul,Prod.eta] using near⟩
  have covered (z : ℝ) (pos : 0<z) (low : z≤4/5) : ((-9)*z,z)∈(ms 0).closedSegment := by
    by_contra miss
    exact gap ⟨z,pos,low,miss⟩
  let a := min (ms 0).startPoint.2 (ms 0).endPoint.2
  let b := max (ms 0).startPoint.2 (ms 0).endPoint.2
  have enough : (4/5:ℝ)≤b := (height_range (covered (4/5) (by norm_num) le_rfl)).2
  have atApex : a≤0 := by
    by_contra! positive
    let z := min (a/2) (2/5)
    have zPos : 0<z := lt_min (half_pos positive) (by norm_num)
    have zLow : z≤4/5 := (min_le_right _ _).trans (by norm_num)
    have before : z<a := (min_le_left _ _).trans_lt (half_lt_self positive)
    exact before.not_ge (height_range (covered z zPos zLow)).1
  let longer := Function.update ms 0 (lowerExtension (ms 0) enough)
  have same (j : Fin 4) (other : j≠0) : longer j=ms j := Function.update_of_ne other _ _
  have extendedLine : side (longer 0) (-9) 0 := by
    simp only [longer,Function.update_self]
    constructor <;> simp [lowerExtension]
  have extended : Layout longer (-9) 8 1 K :=
    ⟨extendedLine,(same 1 (by decide)).symm ▸ geo.right,(same 2 (by decide)).symm ▸ geo.near,
      (same 3 (by decide)).symm ▸ geo.far,geo.heights⟩
  have order : min a (-1/50)<b :=
    (min_le_right _ _).trans_lt ((by norm_num : (-1/50:ℝ)<4/5).trans_le enough)
  have lo : min (longer 0).startPoint.2 (longer 0).endPoint.2=min a (-1/50) := by
    simpa only [longer,Function.update_self,lowerExtension] using min_eq_left order.le
  have hi : max (longer 0).startPoint.2 (longer 0).endPoint.2=b := by
    simpa only [longer,Function.update_self,lowerExtension] using max_eq_right order.le
  have contained : (ms 0).closedSegment ⊆ (longer 0).closedSegment := by
    intro z hit
    have height := height_range hit
    apply member_at_height extendedLine (side_at_closed_point geo.left hit)
    · rw [lo]
      exact (min_le_left _ _).trans height.1
    · rw [hi]
      exact height.2
  have removed (z : Point) (hit : z∈(longer 0).closedSegment)
      (miss : z∉(ms 0).closedSegment) : z.2<0 := by
    by_contra! high
    exact miss (member_at_height geo.left (side_at_closed_point extendedLine hit)
      (atApex.trans high) (by simpa only [hi] using (height_range hit).2))
  have above (j : Fin 4) (other : j≠0) (z : Point) (hit : z∈(ms j).closedSegment) : 0≤z.2 := by
    rcases index_values j with rfl | rfl | rfl | rfl
    · exact (other rfl).elim
    · exact (by norm_num : (0:ℝ)≤1/100).trans (rightAbove z hit)
    · rw [level_at_closed_point geo.near hit]
      norm_num
    · rw [level_at_closed_point geo.far hit]
      exact zero_le_one.trans geo.heights.le
  have leftFits : (boxRanges 0).Fits (longer 0) := by
    refine ⟨by simpa [boxRanges,ranges,Face.fits] using extendedLine,?_,?_⟩
    · simp [boxRanges,ranges,Bounds.containsReal]
    · intro l u tag z on after before
      norm_num [boxRanges,ranges] at tag
      obtain ⟨rfl,rfl⟩ := tag
      apply member_at_height extendedLine (by simpa [boxRanges,ranges,Face.signedReal] using on)
      · rw [lo]
        exact (min_le_right _ _).trans (by simpa [boxRanges,ranges,Face.coordReal,neg_div,one_div] using after)
      · rw [hi]
        exact le_trans (by simpa [boxRanges,ranges,Face.coordReal] using before) enough
  have rightFits : (boxRanges 1).Fits (longer 1) := by
    refine ⟨by simpa [boxRanges,ranges,Face.fits] using extended.right,?_,?_⟩
    · intro z hit
      have floor := rightAbove z (same 1 (by decide) ▸ hit)
      simpa [boxRanges,ranges,Bounds.containsReal,Face.coordReal] using floor
    · intro l u tag
      simp [boxRanges,ranges] at tag
  obtain ⟨i,near⟩ := common_escape_interval_with_any_horizontal_spans extended small leftFits rightFits
  let h : ℝ := -69/10
  have axis : h≠0 := by norm_num [h]
  let center : ℝ := trialSlope i
  let radius : ℝ := 1/1000000
  obtain ⟨v,vLo,vHi,regular⟩ := avoid_finite_lists
    (fun n => (endpointSlopes ms p n).map (fun s => h*s)) (center-radius) (center+radius) (by
      dsimp [radius]
      linarith)
  have angle : |v-(trialSlope i:ℝ)|≤1/1000000 := by
    have inside : |v-center|<radius := abs_lt.mpr ⟨by linarith only [vLo],by linarith only [vHi]⟩
    exact inside.le
  have escapes : EscapesWithReflectingTips ms ⟨p,(h,v)⟩ :=
    escape_after_retracting_below_mirrors geo.left extendedLine same contained removed above
      (by linarith only [tall]) (near p v x y angle).1
  have scaling : h*(v/h)=v := by rw [mul_comm,div_mul_cancel₀ _ axis]
  have avoids (n : ℕ) : v/h∉endpointSlopes ms p n :=
    fun member => regular n (List.mem_map.mpr ⟨v/h,member,scaling⟩)
  refine ⟨h,v/h,axis,regular_escape_gives_common_interval axis avoids outside disjoint (.inl ?_)⟩
  rwa [scaling]

#print axioms common_escape_interval_with_free_left_and_horizontal_spans

end OMA.S_mo_286155.ObtuseCloseCapsFreeSpans
