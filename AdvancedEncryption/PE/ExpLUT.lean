import PE.ExpLUT.Prog.EncTimeConf
import PE.ExpLUT.Prog.EncTightBase
import PE.ExpLUT.Prog.EncTightInit
import PE.ExpLUT.Prog.EncTightCert
import PE.ExpLUT.Prog.EncTightCore
import PE.ExpLUT.Prog.EncTimeTight
import PE.ExpLUT.Prog.EncTightPrep
import PE.ExpLUT.Prog.EncTightFront
import PE.ExpLUT.Prog.EncSamplerTimeConf
import PE.ExpLUT.Prog.DecSteps
import PE.ExpLUT.Prog.DecSplit
import PE.ExpLUT.Prog.DecRounds
import PE.ExpLUT.Prog.DecRoundT
import PE.ExpLUT.Prog.DecRound
import PE.ExpLUT.Prog.DecRep
import PE.ExpLUT.Prog.DecMul
import PE.ExpLUT.Prog.DecLut
import PE.ExpLUT.Prog.DecFront
import PE.ExpLUT.Prog.DecFinalD
import PE.ExpLUT.Prog.DecFinal
import PE.ExpLUT.Prog.DecEnc
import PE.ExpLUT.Prog.DecCoefMath
import PE.ExpLUT.Prog.DecCoef
import PE.ExpLUT.Prog.DecCalls
import PE.ExpLUT.Prog.DecBlocks
import PE.ExpLUT.Prog.DecAlg
import PE.ExpLUT.Prog.KeyVM
import PE.ExpLUT.Prog.KeyTryVM
import PE.ExpLUT.Prog.KeyCoins
import PE.ExpLUT.Prog.KeyCoinVM
import PE.ExpLUT.Prog.KeySample
import PE.ExpLUT.Prog.KeyBoxTest
import PE.ExpLUT.Prog.KeyBoxLoop
import PE.ExpLUT.Prog.KeyShift
import PE.ExpLUT.Prog.KeyDecompose
import PE.ExpLUT.Prog.KeyPublicRow
import PE.ExpLUT.Prog.KeyGather
import PE.ExpLUT.Prog.KeyRowAut
import PE.ExpLUT.Prog.KeyBHCodec
import PE.ExpLUT.Prog.KeyCoefficients
import PE.ExpLUT.Prog.KeyGadget
import PE.ExpLUT.Prog.KeyPublicMachine
import PE.ExpLUT.Prog.KeyTarget
import PE.ExpLUT.Prog.KeyCorrection
import PE.ExpLUT.Prog.KeyProposal
import PE.ExpLUT.Prog.KeyAccept
import PE.ExpLUT.Prog.KeyTryLaw
import PE.ExpLUT.Prog.KeyEvalCodec
import PE.ExpLUT.Prog.KeyEvalRead
import PE.ExpLUT.Prog.KeyEvalFront
import PE.ExpLUT.Prog.KeyEvalInit
import PE.ExpLUT.Prog.KeyCandidate
import PE.ExpLUT.Prog.KeyInput
import PE.ExpLUT.Prog.KeyCore
import PE.ExpLUT.Prog.KeyOutput
import PE.ExpLUT.Prog.KeyBranch
import PE.ExpLUT.Prog.KeyFront
import PE.ExpLUT.Prog.KeyMachine
import PE.ExpLUT.Prog.KeySizeBasic
import PE.ExpLUT.Prog.KeyGatherSize
import PE.ExpLUT.Prog.KeyAcceptSize
import PE.ExpLUT.Prog.KeyCorrectionSize
import PE.ExpLUT.Prog.KeyCoefficientSize
import PE.ExpLUT.Prog.KeyPublicSize
import PE.ExpLUT.Prog.KeyDigitsSize
import PE.ExpLUT.Prog.KeyTrySize
import PE.ExpLUT.Prog.KeyPrepareSize
import PE.ExpLUT.Prog.KeyProgramSize
import PE.ExpLUT.Prog.KeySizeConf
import PE.ExpLUT.Prog.KeyTimeBasic
import PE.ExpLUT.Prog.KeyTimeMoves
import PE.ExpLUT.Prog.KeyTimeChecked
import PE.ExpLUT.Prog.KeyTimeLoad
import PE.ExpLUT.Prog.KeyTimeRing
import PE.ExpLUT.Prog.KeyTimeBinary
import PE.ExpLUT.Prog.KeyTimeInvariant
import PE.ExpLUT.Prog.KeyTimeCounted
import PE.ExpLUT.Prog.KeyTimeArithmetic
import PE.ExpLUT.Prog.KeyTimeOpInvariant
import PE.ExpLUT.Prog.KeyTimeControl
import PE.ExpLUT.Prog.KeyTimeAppend
import PE.ExpLUT.Prog.KeyTimeLoadScratch
import PE.ExpLUT.Prog.KeyTimeNat
import PE.ExpLUT.Prog.KeyTimeTemplates
import PE.ExpLUT.Prog.KeyTimeInit
import PE.ExpLUT.Prog.KeyTimeScratch
import PE.ExpLUT.Prog.KeyTimeMoveScratch
import PE.ExpLUT.Prog.KeyTimeRead
import PE.ExpLUT.Prog.KeyTimeEvalInputs
import PE.ExpLUT.Prog.KeyTimeLayout
import PE.ExpLUT.Prog.KeyTimeCoefV
import PE.ExpLUT.Prog.KeyTimeGrowth
import PE.ExpLUT.Prog.KeyTimeBitLoop
import PE.ExpLUT.Prog.KeyTimeCoefA
import PE.ExpLUT.Prog.KeyTimeMatrixGrowth
import PE.ExpLUT.Prog.KeyTimeMatAdd
import PE.ExpLUT.Prog.KeyTimeGadget
import PE.ExpLUT.Prog.KeyTimeMatAddExact
import PE.ExpLUT.Prog.KeyTimeDigitAcc
import PE.ExpLUT.Prog.KeyTimeInner
import PE.ExpLUT.Prog.KeyTimeColumns
import PE.ExpLUT.Prog.KeyTimeMatrix
import PE.ExpLUT.Prog.KeyTimeAutomorphism
import PE.ExpLUT.Prog.KeyTimeChain
import PE.ExpLUT.Prog.KeyTimeCoefFlexible
import PE.ExpLUT.Prog.KeyTimeEval
import PE.ExpLUT.Prog.KeyTimeEvalReady
import PE.ExpLUT.Prog.KeyTimePrepare
import PE.ExpLUT.Prog.KeyTimeDecode
import PE.ExpLUT.Prog.KeyTimeDecodeQueue
import PE.ExpLUT.Prog.KeyTimeCandidate
import PE.ExpLUT.Prog.KeyTimeCoins
import PE.ExpLUT.Prog.KeyTimeQueueArithmetic
import PE.ExpLUT.Prog.KeyTimeGather
import PE.ExpLUT.Prog.KeyTimeShift
import PE.ExpLUT.Prog.KeyTimeCorrectionLoad
import PE.ExpLUT.Prog.KeyTimeCorrectionCoord
import PE.ExpLUT.Prog.KeyTimeCorrection
import PE.ExpLUT.Prog.KeyTimeDecompose
import PE.ExpLUT.Prog.KeyTimeTarget
import PE.ExpLUT.Prog.KeyTimeDigitsTail
import PE.ExpLUT.Prog.KeyTimePowers
import PE.ExpLUT.Prog.KeyTimeNegativeReady
import PE.ExpLUT.Prog.KeyTimePrefix
import PE.ExpLUT.Prog.KeyTimeGatherAut
import PE.ExpLUT.Prog.KeyTimeBH
import PE.ExpLUT.Prog.KeyTimePublicKernels
import PE.ExpLUT.Prog.KeyTimeProposal
import PE.ExpLUT.Prog.KeyTimeAssembly
import PE.ExpLUT.Prog.KeyTimeRadius
import PE.ExpLUT.Prog.KeyTimeAcceptInit
import PE.ExpLUT.Prog.KeyTimeBoxDigits
import PE.ExpLUT.Prog.KeyTimeBoxFamily
import PE.ExpLUT.Prog.KeyTimeAccept
import PE.ExpLUT.Prog.KeyTimeCore
import PE.ExpLUT.Prog.KeyTimeOutput
import PE.ExpLUT.Prog.KeyTimeLiteral
import PE.ExpLUT.Prog.KeyTimeEnter
import SigabaNeoStd.Lattices.ProgAlgo.Mersenne.VMUtil
import SigabaNeoStd.Lattices.ProgAlgo.Mersenne.VMIO
import PE.ExpLUT.Prog.KeyTryMath
import PE.ExpLUT.Prog.KeyLut
import PE.ExpLUT.Prog.KeyEval
import PE.ExpLUT.Prog.KeyBoxW
import PE.ExpLUT.Prog.AuthWCost
import PE.ExpLUT.Prog.AuthW
import PE.ExpLUT.Prog.Words
import PE.ExpLUT.Prog.UnifCanon
import PE.ExpLUT.Prog.SetupTime
import PE.ExpLUT.Prog.SetupSize
import PE.ExpLUT.Prog.SetupP
import PE.ExpLUT.Prog.SetupGad
import PE.ExpLUT.Prog.SetupConf
import PE.ExpLUT.Prog.Samplers
import PE.ExpLUT.Prog.Eval
import PE.ExpLUT.Prog.EncSamplersConf
import PE.ExpLUT.Prog.EncSamplers
import PE.ExpLUT.Prog.EncRow
import PE.ExpLUT.Basic
import PE.ExpLUT.Ops
import PE.ExpLUT.LUT
import PE.ExpLUT.Eval
import PE.ExpLUT.Noise
import PE.ExpLUT.Canonical
import PE.ExpLUT.NegacyclicNorm
import PE.ExpLUT.Scheme
import PE.ExpLUT.Correctness
import PE.ExpLUT.KeyGen
import PE.ExpLUT.CorrectBound
import PE.ExpLUT.Laws
import PE.ExpLUT.SimForm
import PE.ExpLUT.SimEval
import PE.ExpLUT.SimBound
import PE.ExpLUT.SimTrap
import PE.ExpLUT.SimKeys
import PE.ExpLUT.SimTrapRev
import PE.ExpLUT.GameChain
import PE.ExpLUT.Params.Conf
import PE.ExpLUT.Params.Noise
import PE.ExpLUT.Params.Correct
import PE.ExpLUT.BPBridge
import PE.ExpLUT.AH.Final
import PE.ExpLUT.FloodBound
import PE.ExpLUT.AH.Flood
import PE.ExpLUT.AH.CircBridge
import PE.ExpLUT.AH.RedChain
import PE.ExpLUT.Prog.RedDecode
import PE.ExpLUT.AH.RedConst
import PE.ExpLUT.Prog.AuthWX
import PE.ExpLUT.AH.RedSecret
import PE.ExpLUT.AH.RedCompsR
import PE.ExpLUT.Prog.RedSetup
import PE.ExpLUT.Prog.EncWordMath
import SigabaNeoStd.Lattices.ProgAlgo.Mersenne.EncPhases
import SigabaNeoStd.Lattices.ProgAlgo.Mersenne.EncTail
import PE.ExpLUT.Prog.EncTailMath
import PE.ExpLUT.Prog.EncHelperMath
import PE.ExpLUT.Prog.EncAutMath
import PE.ExpLUT.Prog.EncDigitMath
import PE.ExpLUT.Prog.EncDigitCodec
import PE.ExpLUT.Prog.EncAutPhase
import PE.ExpLUT.Prog.EncInputPhase
import PE.ExpLUT.Prog.EncInputCodec
import PE.ExpLUT.Prog.EncTailCodec
import PE.ExpLUT.Prog.EncHelpers
import PE.ExpLUT.Prog.EncAutomorphisms
import PE.ExpLUT.Prog.EncBPhase
import PE.ExpLUT.Prog.EncCore
import PE.ExpLUT.Prog.EncInit
import PE.ExpLUT.Prog.EncInitSpec
import PE.ExpLUT.Prog.EncComplete
import PE.ExpLUT.Prog.EncMachineConf
import PE.ExpLUT.Prog.EncFront
import SigabaNeoStd.Lattices.ProgAlgo.Mersenne.EncCb
import PE.ExpLUT.Prog.KeyTimeInvalid
import PE.ExpLUT.Prog.KeyTimeFront
import PE.ExpLUT.AH.Correct
import PE.ExpLUT.SubmissionCore
import PE.ExpLUT.AH.RedConstDc
import PE.ExpLUT.Prog.RedSetupPUC
import PE.ExpLUT.Prog.RedSetupP
import PE.ExpLUT.Prog.RedSetupPDc
import PE.ExpLUT.Prog.RedSetupPSize
import PE.ExpLUT.Prog.RedKeyU
import PE.ExpLUT.Prog.RedKeyTry
import PE.ExpLUT.Prog.RedKeyX
import PE.ExpLUT.Prog.RedKeySimTD
import PE.ExpLUT.Prog.RedKeySimES
import PE.ExpLUT.Prog.RedKeySimEMath
import PE.ExpLUT.Prog.RedKeySimE
import SigabaNeoStd.Lattices.ProgAlgo.Mersenne.VMHandler
import PE.ExpLUT.Prog.RedPubPMath
import PE.ExpLUT.Prog.RedPubPInst
import PE.ExpLUT.Prog.DecDescConf
import SigabaNeoStd.Lattices.ProgAlgo.Mersenne.VMFlowClock
import PE.ExpLUT.Prog.RedChalPhases
import PE.ExpLUT.Prog.RedChalDc
import PE.ExpLUT.Prog.RedPubPComps
import PE.ExpLUT.SubmissionDec
import PE.ExpLUT.SubmissionAssembly
import PE.ExpLUT.Prog.RedKeyMComp
import PE.ExpLUT.Prog.RedKeyTTop
import PE.ExpLUT.Prog.RedKeyMidPk
import PE.ExpLUT.Prog.RedKeyPktBridge
import PE.ExpLUT.Prog.RedKeyPktStateD
import PE.ExpLUT.Prog.RedKeyPktOk
import PE.ExpLUT.SubmissionKey
import PE.ExpLUT.Prog.RedKeyTSpec
import PE.ExpLUT.Prog.RedKeyC4
import PE.ExpLUT.Prog.RedKeyC3Fin
import PE.ExpLUT.Prog.RedKeyC3M
import PE.ExpLUT.Prog.RedKeyCW
import PE.ExpLUT.Prog.RedKeyCWPk
import PE.ExpLUT.Submission
import PE.ExpLUT.Prog.DecTight
/-!
# Predicate encryption from lookup tables over exponents (ePrint 2026/2539 §4–§5)

The algebra of §4 and the scheme and correctness of §5, over an abstract ring with automorphisms
(`SigabaNeo.Lattices.ExpRing`); see `PE/ExpLUT/PLAN.md`.

* `Basic`: the setting (`Setting`), encodings (`Encodes`), gadget ciphertexts (`IsGC`).
* `Ops`: Add, SMul, Mul (eq. (1)), Aut_k (eq. (2)) with exact output equations.
* `LUT`: the rounds along the binary basis and the lookup tables (Lemma 8).
* `Eval`: branching programs over encodings (Lemma 9, exact).
* `Noise`: norm-level bounds (Lemma 9's `γ`, `Δ`).
* `Canonical`, `NegacyclicNorm`: the canonical setting `idx j = g^j` (Lemma 8 discharged) and the
  coefficient norm of `ℤ_q[X]/(X^{2^e} + 1)`.
* `Scheme`: Setup, Enc, KeyGen matrices (eq. (3)), Dec (§5.1).
* `Correctness`: eq. (4) and Theorem 1 exactly; `CorrectBound`: at the norm level.
* `KeyGen`: keys by box rejection, with a trapdoor-independent law.
* `Laws`: the laws of the coins; Theorem 1 in probability.

The proof of Theorem 2 (Appendix A):

* `SimForm`, `SimEval`, `SimBound`: simulation forms (Definition 3), Lemma 10, Corollary 1 and the
  coefficient bound `B_R̂`.
* `SimTrap`, `SimKeys`: Lemma 11 (the gadget trapdoor `X` and `T_sim`), the key laws.
* `HybLaws`, `HybView`, `Hybrid0`, `Hybrid12`, `Hybrid3`, `Reduction`, `Hybrid5`, `Hybrid5U`,
  `Hybrid6`: the hybrids H0–H6 and the reduction to circular Ring-LWE.
* `GameChain`: the chain over the generic attribute-hiding game.
* `Params/Conf`: the concrete configuration (`q = 2^{2^16} − 1`, `n = 2^24`, `W = 2^22`, `m̄`, laws,
  key boxes and their cover bound); `Params/Noise`: the noise certificate (Lemma 9, Lemma 11's
  shift, `corrBound < q/4`); `Params/Correct`: correctness at the concrete parameters.
* `BPBridge`: the universe's programs of width `w8` as branching programs; correctness for them.
* `AH/*` (package G): attribute hiding of the implementation (`AH/Final.attributeHiding_Dc`).
-/
