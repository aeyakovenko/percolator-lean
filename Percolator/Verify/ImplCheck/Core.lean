import LeanSVM.Svm.Checker
import Percolator.Core.Program

#impl_check Percolator.Core Percolator.Core.runProgram
  [Percolator.Core.Program, Percolator.Core.Compiled.Places, Percolator.Core.Compiled.Portfolio,
    Percolator.Core.Compiled.Takeover, Percolator.Core.Compiled.Trade]
  shared [Percolator.Layout, Percolator.Records, Percolator.MatcherRequest]
