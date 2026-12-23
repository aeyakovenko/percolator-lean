// The Limit book's quote against an expired order, through a stand-in Percolator.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const SYSVAR: &str = "Sysvar1nstructions1111111111111111111111111";

fn put(d: &mut [u8], o: usize, v: &[u8]) { d[o..o + v.len()].copy_from_slice(v) }
fn word(d: &[u8], o: usize) -> u64 { u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) }

fn main() {
    let elf = std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let fwd_elf = std::fs::read(std::env::args().nth(2).unwrap()).unwrap();
    let mut failed = false;
    // (expiry of the cheaper sell order, is the dearer one there, price and size the quote must answer)
    for (expiry, second, want) in [(500u64, true, (1_000_900u64, 400u64)), (2000, true, (1_000_100, 400)),
        (0, true, (1_000_100, 400)), (500, false, (0, 0))] {
        let mut svm = LiteSVM::new();
        let matcher = Keypair::new().pubkey();
        let dex_prog = Keypair::new().pubkey();
        svm.add_program(matcher, &elf).unwrap();
        svm.add_program(dex_prog, &fwd_elf).unwrap();
        svm.warp_to_slot(1000);
        let payer = Keypair::new();
        svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
        let key = || Keypair::new().pubkey();
        let (dex, owner, book, pfl) = (key(), key(), key(), key());

        let mut b = vec![0u8; 896];
        put(&mut b, 0, b"MRET");
        put(&mut b, 144, owner.as_ref());
        put(&mut b, 176, dex_prog.as_ref());
        put(&mut b, 208, dex.as_ref());
        for (i, price, until) in [(0usize, 1_000_100u64, expiry), (1, 1_000_900, 0)].into_iter().take(1 + second as usize) {
            let at = 256 + 80 * i;
            put(&mut b, at, &[1, 0, 0, 0, 0xFF]); // active, limit order, sells
            put(&mut b, at + 8, &1u64.to_le_bytes());
            put(&mut b, at + 16, &price.to_le_bytes());
            put(&mut b, at + 32, &1000u64.to_le_bytes());
            put(&mut b, at + 40, &until.to_le_bytes());
        }
        let mut p = vec![0u8; 976];
        put(&mut p, 0, b"PFLO");
        put(&mut p, 24, dex.as_ref());
        put(&mut p, 56, owner.as_ref());
        put(&mut p, 112, book.as_ref());
        svm.set_account(book, Account { lamports: 10_000_000, data: b, owner: matcher, executable: false,
            rent_epoch: 0 }).unwrap();
        svm.set_account(pfl, Account { lamports: 10_000_000, data: p, owner: dex_prog, executable: false,
            rent_epoch: 0 }).unwrap();

        // Percolator's head: tag 23; the stand-in sends the matcher what follows
        let mut ix = vec![0u8; 20];
        ix[0] = 23;
        ix.extend_from_slice(&[2, 1, 0, 0, 0, 0, 0, 0]);
        ix.extend_from_slice(&7u64.to_le_bytes());
        ix.extend_from_slice(&[1, 0, 0, 0, 0, 0, 0, 0]); // the taker buys
        for w in [1u64, 400, 1_000_000, 500, 0] { ix.extend_from_slice(&w.to_le_bytes()); }
        let ro = |k: Address| AccountMeta::new_readonly(k, false);
        let ins = Instruction { program_id: dex_prog, accounts: vec![ro(dex), ro(key()), ro(payer.pubkey()), ro(pfl),
            ro(matcher), AccountMeta::new(book, false), ro(SYSVAR.parse().unwrap()), ro(key())], data: ix };
        let tx = Transaction::new(&[&payer], Message::new(&[ins], Some(&payer.pubkey())), svm.latest_blockhash());
        match svm.send_transaction(tx) {
            Ok(_) => {
                let d = svm.get_account(&book).unwrap().data;
                let got = (word(&d, 16), word(&d, 24));
                let ok = if want.1 == 0 { got.1 == 0 } else { got == want };
                failed |= !ok;
                println!("expiry {expiry} second {second}: quote {:?}, want {:?} {}", got, want,
                    if ok { "ok" } else { "WRONG" });
            }
            // nothing left to quote: the program refuses with `noMatchingOrder`
            Err(e) => {
                let none = want.1 == 0 && format!("{:?}", e.err) == "InstructionError(0, Custom(301))";
                failed |= !none;
                println!("expiry {expiry} second {second}: {:?} {}", e.err, if none { "ok" } else { "WRONG" });
            }
        }
    }
    std::process::exit(failed as i32);
}
