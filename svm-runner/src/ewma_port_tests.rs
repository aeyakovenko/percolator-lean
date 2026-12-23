//! Runs the EwmaOracle suite of `boring_tests` on its own.
use super::*;

#[test]
fn ewma_oracle_suite() {
    let elf = |name: &str| std::fs::read(repo_root().join("build").join(name)).unwrap();
    boring_tests::test_41_ewma_oracle_after_hours_and_terminal_resolution(
        &elf("percolator.so"),
        &elf("ewma_oracle.so"),
    );
}
