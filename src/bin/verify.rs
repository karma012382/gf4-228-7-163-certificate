use gf4_code_certificate::{altered, check, setup};
use std::process::ExitCode;

/// Larger files are rejected without being read.
const LIMIT: u64 = 1 << 20;

fn read(path: &std::ffi::OsStr) -> std::io::Result<Vec<u8>> {
    if std::fs::metadata(path)?.len() > LIMIT {
        return Err(std::io::Error::other("the file is too large for a proof"));
    }
    std::fs::read(path)
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (path, test) = match args.as_slice() {
        [path] => (path, false),
        [path, option] if option == "--test" => (path, true),
        _ => {
            eprintln!("usage: verify <proof file> [--test]");
            return ExitCode::from(2);
        }
    };
    let proof = match read(path) {
        Ok(proof) => proof,
        Err(error) => {
            eprintln!("REJECT ({error})");
            return ExitCode::FAILURE;
        }
    };
    let (params, vk) = setup();
    if !check(&params, &vk, &proof) {
        eprintln!("REJECT");
        return ExitCode::FAILURE;
    }
    println!("ACCEPT linear [228,7,d] code over GF(4) with d >= 163");
    if test {
        let cases = altered(&proof);
        for (name, bytes) in &cases {
            if check(&params, &vk, bytes) {
                eprintln!("FAILURE: accepted an altered proof ({name})");
                return ExitCode::FAILURE;
            }
        }
        println!("{} negative checks passed", cases.len());
    }
    ExitCode::SUCCESS
}
