use gf4_code_certificate::{altered, check, setup};

#[test]
fn accepts_the_certificate_and_rejects_altered_copies() {
    let proof = include_bytes!("../gf4code.proof");
    let (params, vk) = setup();
    assert!(check(&params, &vk, proof));
    for (name, bytes) in altered(proof) {
        assert!(!check(&params, &vk, &bytes), "accepted: {name}");
    }
}
