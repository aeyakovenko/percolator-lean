import Percolator.Core.Audit.Ledger
import Percolator.Core.Proofs.LedgerC13
import Percolator.Core.Proofs.LedgerC14
import Percolator.Core.Proofs.LedgerNVHelpers
import LeanSVM.Verify.WitnessExecTactic

/-!
# Percolator.Core.Proofs.WithdrawReachNVData

Non-vacuity for `WithdrawCollateralIMReachable` (#347): from genesis (`InitDex`) through
`CreateMarket`, two `InitPortfolio`, two `DepositCollateral` and an opening `Trade` to a portfolio
with one open leg, then `WithdrawCollateral`, all on the real `Percolator.Core.dispatch`.

The account literals `L1`..`L8` are the states after each transaction. They are not trusted:
the kernel re-runs every transaction and compares the result (`stepOk`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Percolator.Core.Proofs.WithdrawReachNV

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Proofs Percolator.Core.Abi
open LeanSVM.Verify.WitnessExecTactic (stepPost eq_ok_stepPost_of_stepOk)

def lit (n : Nat) (l : List UInt8) : ByteArray :=
  ⟨(l ++ List.replicate (n - l.length) 0).toArray⟩

def a0 : ChainAcct :=
  ⟨⟨586493738162864214, 2014822435548475087, 4800658207026962696, 13964761437185726837⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 136 [80, 68, 69, 88, 0, 255, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 1], false⟩
def a1 : ChainAcct :=
  ⟨⟨7, 7, 7, 7⟩, ⟨0, 0, 0, 0⟩, 7960720, lit 0 [], false⟩
def a2 : ChainAcct :=
  ⟨⟨6, 6, 6, 6⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 1, lit 82 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 1], false⟩
def a3 : ChainAcct :=
  ⟨⟨1747376017611121744, 7214685204223234083, 673637723842562055, 6578265718914566014⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 2039280, lit 165 [6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩
def a4 : ChainAcct :=
  ⟨⟨9, 9, 9, 9⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [], false⟩
def a5 : ChainAcct :=
  ⟨⟨8, 8, 8, 8⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 1, lit 165 [6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 64, 13, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩
def a6 : ChainAcct :=
  ⟨⟨10, 10, 10, 10⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 464 [], false⟩
def a7 : ChainAcct :=
  ⟨⟨777, 0, 0, 0⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [], false⟩
def a8 : ChainAcct :=
  ⟨⟨586493738162864214, 2014822435548475087, 4800658207026962696, 13964761437185726837⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 136 [80, 68, 69, 88, 0, 255, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 2], false⟩
def a9 : ChainAcct :=
  ⟨⟨10, 10, 10, 10⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 464 [77, 75, 84, 80, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 64, 66, 15, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 208, 7, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 64, 66, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 202, 154, 59, 0, 0, 0, 0, 0, 202, 154, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], false⟩
def a10 : ChainAcct :=
  ⟨⟨9, 9, 9, 9⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [80, 70, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7], false⟩
def a11 : ChainAcct :=
  ⟨⟨777, 0, 0, 0⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [80, 70, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7], false⟩
def a12 : ChainAcct :=
  ⟨⟨586493738162864214, 2014822435548475087, 4800658207026962696, 13964761437185726837⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 136 [80, 68, 69, 88, 0, 255, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 160, 134, 1, 0, 0, 0, 0, 0, 160, 134, 1], false⟩
def a13 : ChainAcct :=
  ⟨⟨1747376017611121744, 7214685204223234083, 673637723842562055, 6578265718914566014⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 2039280, lit 165 [6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 160, 134, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩
def a14 : ChainAcct :=
  ⟨⟨9, 9, 9, 9⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [80, 70, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 160, 134, 1], false⟩
def a15 : ChainAcct :=
  ⟨⟨8, 8, 8, 8⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 1, lit 165 [6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 160, 134, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩
def a16 : ChainAcct :=
  ⟨⟨586493738162864214, 2014822435548475087, 4800658207026962696, 13964761437185726837⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 136 [80, 68, 69, 88, 0, 255, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 13, 3, 0, 0, 0, 0, 0, 64, 13, 3], false⟩
def a17 : ChainAcct :=
  ⟨⟨1747376017611121744, 7214685204223234083, 673637723842562055, 6578265718914566014⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 2039280, lit 165 [6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 64, 13, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩
def a18 : ChainAcct :=
  ⟨⟨8, 8, 8, 8⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 1, lit 165 [6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩
def a19 : ChainAcct :=
  ⟨⟨777, 0, 0, 0⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [80, 70, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 160, 134, 1], false⟩
def a20 : ChainAcct :=
  ⟨⟨9, 9, 9, 9⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [80, 70, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 184, 130, 1, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 232, 3], false⟩
def a21 : ChainAcct :=
  ⟨⟨10, 10, 10, 10⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 464 [77, 75, 84, 80, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 64, 66, 15, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 208, 7, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 0, 0, 0, 0, 64, 66, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 202, 154, 59, 0, 0, 0, 0, 0, 202, 154, 59, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64], false⟩
def a22 : ChainAcct :=
  ⟨⟨777, 0, 0, 0⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [80, 70, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 184, 130, 1, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 232, 3], false⟩
def a23 : ChainAcct :=
  ⟨⟨586493738162864214, 2014822435548475087, 4800658207026962696, 13964761437185726837⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 136 [80, 68, 69, 88, 0, 255, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113, 2, 0, 0, 0, 0, 0, 0, 113, 2], false⟩
def a24 : ChainAcct :=
  ⟨⟨1747376017611121744, 7214685204223234083, 673637723842562055, 6578265718914566014⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 2039280, lit 165 [6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 80, 100, 191, 226, 58, 237, 63, 24, 35, 16, 254, 219, 247, 181, 31, 100, 7, 72, 240, 212, 240, 61, 89, 9, 126, 71, 8, 118, 209, 177, 74, 91, 0, 113, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩
def a25 : ChainAcct :=
  ⟨⟨9, 9, 9, 9⟩, ⟨13069268253147808456, 6738183225759319724, 2680782695528375560, 9818252964530392193⟩, 1, lit 976 [80, 70, 76, 79, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 86, 64, 48, 142, 242, 164, 35, 8, 207, 174, 90, 132, 84, 22, 246, 27, 8, 225, 231, 77, 52, 93, 159, 66, 117, 89, 135, 228, 137, 204, 204, 193, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 120, 230, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 232, 3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 232, 3], false⟩
def a26 : ChainAcct :=
  ⟨⟨8, 8, 8, 8⟩, ⟨10637895772709248262, 12428223917890587609, 10463932726783620124, 12178014311288245306⟩, 1, lit 165 [6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 64, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], false⟩

def L1 : List ChainAcct := [a0, a1, a2, a3, a4, a5, a6, a7]
def L2 : List ChainAcct := [a8, a1, a2, a3, a4, a5, a9, a7]
def L3 : List ChainAcct := [a8, a1, a2, a3, a10, a5, a9, a7]
def L4 : List ChainAcct := [a8, a1, a2, a3, a10, a5, a9, a11]
def L5 : List ChainAcct := [a12, a1, a2, a13, a14, a15, a9, a11]
def L6 : List ChainAcct := [a16, a1, a2, a17, a14, a18, a9, a19]
def L7 : List ChainAcct := [a16, a1, a2, a17, a20, a18, a21, a22]
def L8 : List ChainAcct := [a23, a1, a2, a24, a25, a26, a21, a22]

def k2 : Pubkey := ⟨777, 0, 0, 0⟩
def pfl2 : ChainAcct :=
  ⟨k2, abiVaultPid, 1, ⟨⟨List.replicate PflOff.size.toNat 0⟩⟩, false⟩
def L0 : List ChainAcct := nvAccts0 ++ [freshMktAcct, pfl2]
abbrev mk (l : List ChainAcct) : Chain := WitnessAuto.mkChain 1 l

def cmIx : ByteArray := createMarketIx 1_000_000 2000 1000 100 0 100 1_000_000 100 1000
abbrev msCm : List TxAccMeta :=
  createMarketMetas abiDexKey abiWMktKey abiWMintKey abiWOwnerKey
abbrev msP2 : List TxAccMeta := initPortfolioMetas abiDexKey k2 abiWOwnerKey
abbrev msD2 : List TxAccMeta :=
  vault7Metas abiDexKey k2 abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
abbrev msT : List TxAccMeta :=
  tradeMetas abiDexKey abiWMktKey abiWPflKey abiWOwnerKey k2 abiWOwnerKey
abbrev msW : List TxAccMeta :=
  withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
    splTokenProgId [abiWMktKey]

/-- Account equality, comparing the data as `List UInt8` (`ByteArray` equality costs the kernel
    far more memory). -/
def acctEq (a b : ChainAcct) : Bool :=
  decide (a.key = b.key) && decide (a.owner = b.owner) && decide (a.lamports = b.lamports) &&
  decide (a.data.data.toList = b.data.data.toList) && decide (a.executable = b.executable)

theorem acctEq_sound {a b : ChainAcct} (h : acctEq a b = true) : a = b := by
  obtain ⟨k, o, l, ⟨⟨d⟩⟩, e⟩ := a
  obtain ⟨k', o', l', ⟨⟨d'⟩⟩, e'⟩ := b
  simp only [acctEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

def optEq : Option ChainAcct → Option ChainAcct → Bool
  | none, none => true
  | some a, some b => acctEq a b
  | _, _ => false

theorem optEq_sound : ∀ a b, optEq a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => congrArg some (acctEq_sound h)
  | none, some _, h => by cases h
  | some _, none, h => by cases h

def listEq : List ChainAcct → List ChainAcct → Bool
  | [], [] => true
  | a :: l, b :: l' => acctEq a b && listEq l l'
  | _, _ => false

theorem listEq_sound : ∀ l l', listEq l l' = true → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [listEq, Bool.and_eq_true] at h
    rw [acctEq_sound h.1, listEq_sound l l' h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- The post-state of the transaction on `mk L`. -/
abbrev post (L : List ChainAcct) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : SvmState :=
  stepPost (Percolator.Core.dispatch ACC_MEM_LO (serializeTx (mk L) ms sg ix abiVaultPid))

/-- Meta `j` leaves the account of `L'` behind. A written account is compared field by field with its
    serialized slot, with the data read as a `List` (building the `ByteArray` costs the kernel far
    more). -/
def slotOk (L L' : List ChainAcct) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (j : Nat) : Bool :=
  match ms[j]?, (txAccSpecs (mk L) ms sg)[j]? with
  | some m, some spec =>
    if metaIsWritable ms m.key then
      let t := post L ms sg ix
      let p := accPtr ACC_MEM_LO (txAccSpecs (mk L) ms sg) j
      match (mk L').accts m.key with
      | some a =>
        !(((ms.drop (j + 1)).map TxAccMeta.key).contains m.key) && !spec.isDup &&
        decide (t.readU64 (p + ABI.accLamportsOffset) ≠ 0) &&
        decide (a.key = m.key) &&
        decide (a.owner = readPubkey t (AccountView.ownerPtr p)) &&
        decide (a.lamports = t.readU64 (p + ABI.accLamportsOffset)) &&
        decide (a.data.data.toList =
          List.ofFn (n := (t.readU64 (p + ABI.accDataLenOffset)).toNat)
            fun i => t.mem (AccountView.dataPtr p + UInt64.ofNat i.val)) &&
        decide (a.executable = (spec.isExecutable != 0))
      | none => false
    else optEq ((mk L).accts m.key) ((mk L').accts m.key)
  | _, _ => false

/-- The transaction succeeds on `mk L` and leaves exactly the accounts of `L'`. -/
def stepOk (L L' : List ChainAcct) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Bool :=
  let ks := ms.map TxAccMeta.key
  WitnessAuto.stepOk
      (Percolator.Core.dispatch ACC_MEM_LO (serializeTx (mk L) ms sg ix abiVaultPid)) &&
  (List.range ms.length).all (slotOk L L' ms sg ix) &&
  listEq (L.filter (fun a => !ks.contains a.key)) (L'.filter (fun a => !ks.contains a.key))

theorem commitGo_frame (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) (k : Pubkey) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      k ∉ ms.map TxAccMeta.key →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc k = acc k
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | idx, m :: ms', sp :: ss', acc, hNot => by
    have hNe : k ≠ m.key := fun h => hNot (h ▸ List.mem_cons_self)
    have hRest : k ∉ ms'.map TxAccMeta.key := fun h => hNot (List.mem_cons_of_mem _ h)
    unfold commitAcctsGo
    rw [commitGo_frame allMetas allSpecs sPost k (idx + 1) ms' ss' _ hRest]
    split
    · simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
    · rfl

/-- `commitTx` lookup of a live written slot whose key does not occur again later. -/
theorem commitGo_hit (allMetas : List TxAccMeta) (allSpecs : List SerializedAccSpec)
    (sPost : SvmState) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct) (j : Nat) (m : TxAccMeta) (sp : SerializedAccSpec),
      ms[j]? = some m → ss[j]? = some sp →
      m.key ∉ (ms.drop (j + 1)).map TxAccMeta.key →
      metaIsWritable allMetas m.key = true → sp.isDup = false →
      sPost.readU64 (accPtr ACC_MEM_LO allSpecs (idx + j) + ABI.accLamportsOffset) ≠ 0 →
      commitAcctsGo allMetas allSpecs sPost idx ms ss acc m.key =
        some (readChainAcctFromSlot sPost m.key
          (accPtr ACC_MEM_LO allSpecs (idx + j)) (sp.isExecutable != 0))
  | _, [], _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _, _ :: _, [], _, _, _, _, _, h, _, _, _, _ => by simp at h
  | idx, m0 :: ms', sp0 :: ss', acc, 0, m, sp, hm, hs, hLater, hW, hND, hLive => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm hs
    subst hm hs
    simp only [Nat.add_zero] at hLive ⊢
    simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero] at hLater
    unfold commitAcctsGo
    rw [commitGo_frame allMetas allSpecs sPost m0.key (idx + 1) ms' ss' _ hLater]
    have hNz : (readChainAcctFromSlot sPost m0.key (accPtr ACC_MEM_LO allSpecs idx)
        (sp0.isExecutable != 0)).lamports ≠ 0 := hLive
    simp only [hW, hND, Bool.not_false, Bool.and_true, ↓reduceIte, beq_self_eq_true,
      beq_false_of_ne hNz, Bool.false_eq_true]
  | idx, m0 :: ms', sp0 :: ss', acc, j + 1, m, sp, hm, hs, hLater, hW, hND, hLive => by
    simp only [List.getElem?_cons_succ] at hm hs
    simp only [List.drop_succ_cons] at hLater
    unfold commitAcctsGo
    rw [show idx + (j + 1) = idx + 1 + j by omega] at hLive ⊢
    exact commitGo_hit allMetas allSpecs sPost (idx + 1) ms' ss' _ j m sp hm hs hLater hW hND hLive

theorem run_frame (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (k : Pubkey) (h : k ∉ ms.map TxAccMeta.key) :
    (runCore c abiVaultPid ms sg ix).accts k = c.accts k := by
  unfold runCore executeChainTxn
  dsimp only
  split
  · exact commitGo_frame _ _ _ k _ _ _ _ h
  · rfl

theorem find_filter_out (ks : List Pubkey) (k : Pubkey) (h : k ∉ ks) :
    ∀ l : List ChainAcct,
      (l.filter (fun a => !ks.contains a.key)).find? (fun a => a.key == k) =
        l.find? (fun a => a.key == k)
  | [] => rfl
  | a :: l => by
    have ih := find_filter_out ks k h l
    by_cases ha : a.key = k
    · have hn : a.key ∉ ks := ha ▸ h
      simp [List.filter_cons, hn, ha, h]
    · have hk : (a.key == k) = false := by simpa using ha
      by_cases hm : a.key ∈ ks
      · simp [List.filter_cons, List.find?_cons, hm, hk, ← ih]
      · simp [List.filter_cons, List.find?_cons, hm, hk, ← ih]

theorem stepOk_elim {L L' : List ChainAcct} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (h : stepOk L L' ms sg ix = true) :
    coreOk (mk L) abiVaultPid ms sg ix = true ∧
    (mk L').accts = (runCore (mk L) abiVaultPid ms sg ix).accts := by
  unfold stepOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hStep, hIn⟩, hOut⟩ := h
  have hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx (mk L) ms sg ix abiVaultPid) =
      .ok () (post L ms sg ix) := eq_ok_stepPost_of_stepOk hStep
  have hOk : coreOk (mk L) abiVaultPid ms sg ix = true := coreOk_of_ok hRun
  have hRc : runCore (mk L) abiVaultPid ms sg ix = commitTx (mk L) ms sg (post L ms sg ix) :=
    runCore_of_dispatch_ok hRun
  refine ⟨hOk, funext fun k => ?_⟩
  rw [hRc]
  by_cases hk : k ∈ ms.map TxAccMeta.key
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
    obtain ⟨j, hj, hjm⟩ := List.mem_iff_getElem.mp hm
    have hSlot := hIn j hj
    have hj2 : j < (txAccSpecs (mk L) ms sg).length := by
      rw [txAccSpecs_length]
      exact hj
    unfold slotOk at hSlot
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj2, hjm] at hSlot
    dsimp only at hSlot
    cases hW : metaIsWritable ms m.key with
    | false =>
      rw [hW] at hSlot
      simp only [Bool.false_eq_true, ↓reduceIte] at hSlot
      rw [commitTx_not_writable_eq (mk L) ms sg _ hW]
      exact (optEq_sound _ _ hSlot).symm
    | true =>
      rw [hW] at hSlot
      simp only [↓reduceIte] at hSlot
      split at hSlot
      · rename_i a ha
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hSlot
        obtain ⟨⟨⟨⟨⟨⟨⟨hLater, hND⟩, hLive⟩, hKey⟩, hOwn⟩, hLam⟩, hData⟩, hExec⟩ := hSlot
        have hLater' : m.key ∉ (ms.drop (j + 1)).map TxAccMeta.key := by
          intro hc
          rw [List.contains_iff_mem.mpr hc] at hLater
          cases hLater
        have hit := commitGo_hit ms (txAccSpecs (mk L) ms sg) (post L ms sg ix) 0 ms
          (txAccSpecs (mk L) ms sg) (mk L).accts j m _
          (by rw [List.getElem?_eq_getElem hj, hjm]) (List.getElem?_eq_getElem hj2)
          hLater' hW hND (by rw [Nat.zero_add]; exact hLive)
        rw [Nat.zero_add] at hit
        refine ha.trans (Eq.trans ?_ hit.symm)
        obtain ⟨ak, ao, al, ⟨⟨ad⟩⟩, ae⟩ := a
        unfold readChainAcctFromSlot readByteArray
        simp only at hKey hOwn hLam hData hExec
        subst hKey hOwn hLam hExec
        refine congrArg (fun d : Array UInt8 => some (ChainAcct.mk _ _ _ (ByteArray.mk d) _)) ?_
        exact Array.toList_inj.mp (hData.trans Array.toList_ofFn.symm)
      · cases hSlot
  · rw [← hRc, run_frame _ _ _ _ _ hk]
    change L'.find? (fun a => a.key == k) = L.find? (fun a => a.key == k)
    rw [← find_filter_out _ k hk L', ← find_filter_out _ k hk L, listEq_sound _ _ hOut]

end Percolator.Core.Proofs.WithdrawReachNV
