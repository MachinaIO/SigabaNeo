import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Monomial
import SigabaNeoStd.Lattices.GPU.Run.Words

/-! Execution of the `multiplyMonomial` kernel. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk multiplyMonomial_prog.decoded multiplyMonomial_kernel.body
    "tfhe_multiply_monomial_param_0" "tfhe_multiply_monomial_param_1" "tfhe_multiply_monomial_param_2"
    "tfhe_multiply_monomial_param_3" "tfhe_multiply_monomial_param_4" "tfhe_multiply_monomial_param_5" := by
  check_abi multiplyMonomial_prog multiplyMonomial_kernel

/-- Registers live at the head of iteration `k`. -/
private def moInv (N : ℕ) (e s oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat N), (8, UInt64.ofNat k), (10, e), (13, s), (16, oA + UInt64.ofNat (8 * k))]

/-- One when the coefficient that holds limb `k` keeps the positive amplitude. -/
def moFlag (k : ℕ) (e s : UInt64) : UInt64 :=
  (shrw 64 (shrw 64 (UInt64.ofNat k) (UInt64.ofNat 1) - e) (UInt64.ofNat 10) + s) &&& UInt64.ofNat 1

/-- One output word. -/
def moWord (k : ℕ) (e s : UInt64) : UInt64 :=
  let b : UInt64 := if moFlag k e s = UInt64.ofNat 1 then 1 else 0
  pick k (if b = 0 then UInt64.ofNat 57345 else UInt64.ofNat 8192)
    (if b = 0 then UInt64.ofNat 69889 else UInt64.ofNat 9984)

private theorem mo_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN' : N < 2 ^ 32) {e s oA : UInt64} {k : ℕ}
    (hk : k < N) (hC : (P.env default).code = multiplyMonomial_kernel.body)
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 18 (moInv N e s oA k)) :
    ∃ st', Reach P WL st st' [(k, moWord k e s)] ∧
      Abs st' (if k + 1 < N then 18 else 34) (moInv N e s oA (k + 1)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 11 []
    ((27, moWord k e s) :: moInv N e s oA k) rfl
    ⟨congrArg some (pick_flag k _ _), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.store hC k rfl rfl rfl hwr
  obtain ⟨s3, q3, h3⟩ := h2.block hC 3 []
    ((28, if k + 1 < N then 1 else 0) :: moInv N e s oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), rfl, congrArg some (idx_step k), rfl, rfl, congrArg some (ptr_step oA k), trivial⟩
  obtain ⟨s4, q4, h4⟩ := h3.latch hC (t := 18) rfl rfl
  exact ⟨s4, q1.andThen ((q2.andThen' q3).andThen' q4), h4.tail rfl⟩

theorem mo_terminates {N : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 32)
    (inViews : Fin 2 → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * 1) :
    ptxSemantics.Terminates multiplyMonomial_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N] 2 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N fun k => moWord k (wordAt (inViews 0) 0) (wordAt (inViews 1) 0)) := by
  refine terminates_of_reach_sized kernel_ok (N := N) _ (fun _ => 1) inViews hsz ByteArray.empty 0
    (fun k => moWord k (wordAt (inViews 0) 0) (wordAt (inViews 1) 0)) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  have rd : ∀ i, RdG P WL (inA i) (wordAt (inViews i) 0) := fun i => by
    have := X.rd i 0 Nat.zero_lt_one
    rwa [show inA i + UInt64.ofNat (8 * 0) = inA i by simp] at this
  obtain ⟨s1, q1, h1⟩ := h.block X.code 6 [pA, iD, oD, UInt64.ofNat N]
    [(5, 0), (4, UInt64.ofNat N), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.fall X.code (t := 34) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2.block X.code 11 [inA 0, wordAt (inViews 0) 0, inA 1, wordAt (inViews 1) 0, outA]
    (moInv N (wordAt (inViews 0) 0) (wordAt (inViews 1) 0) outA 0) rfl
    ⟨X.inD 0, rd 0, X.inD 1, rd 1, X.outD, rfl, rfl, rfl, rfl, by simp [look], trivial⟩
  obtain ⟨s4, q4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 18 else 34) (moInv N (wordAt (inViews 0) 0) (wordAt (inViews 1) 0) outA k)) _
    (fun k hk st hst => mo_step hN' hk X.code (X.wr k hk) (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 34, _, q1.andThen (q2.andThen (q3.andThen q4)), h4, Or.inl ⟨rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU
