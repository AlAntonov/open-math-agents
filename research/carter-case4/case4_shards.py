"""Materialize the dense case-4 LRAT at action boundaries and verify the copies."""
import argparse
import hashlib
from pathlib import Path


DIGEST = "4200c93c233945d164d2bef766a6d6c7892396a20af61cc56bad2e6368779eff"

def action_counts(block):
    # In a canonical signed LRAT varint, zero occurs only as a list terminator.
    pos = additions = actions = 0
    while pos < len(block):
        tag = block[pos]
        if tag not in (ord("a"), ord("d")):
            raise ValueError(f"invalid action at byte {pos}")
        pos = block.index(0,pos+1)+1
        if tag == ord("a"):
            pos = block.index(0,pos)+1
            additions += 1
        actions += 1
    return actions, additions


def split(proof, lengths, output):
    output.mkdir(exist_ok=True, parents=True)
    digest = hashlib.sha256()
    offset, next_id = 0, 193299
    manifest = ["part\toffset\tbytes\tactions\tfirst_id\tend_exclusive\tsha256"]
    with proof.open("rb") as stream:
        for i, line in enumerate(lengths.read_text().splitlines()):
            count = int(line)
            if not 0 < count <= 16 * 1024**2:
                raise ValueError(f"Invalid size at part {i}")
            block = stream.read(count)
            if len(block) != count or block[:1] not in (b"a", b"d"):
                raise ValueError(f"Invalid part {i}")
            path = output / f"part-{i:04d}.lratb"
            path.write_bytes(block)
            h = hashlib.sha256(block).hexdigest()
            saved = path.read_bytes()
            if hashlib.sha256(saved).hexdigest() != h:
                raise OSError(path)
            digest.update(saved)
            actions, additions = action_counts(saved)
            manifest.append(f"{path.name}\t{offset}\t{count}\t{actions}\t{next_id}\t{next_id+additions}\t{h}")
            next_id += additions
            offset += count
        if stream.read(1) or digest.hexdigest() != DIGEST or next_id != 2819312:
            raise ValueError("Parts do not reconstruct the case-4 certificate")
    (output / "parts.tsv").write_text("\n".join(manifest) + "\n")
    print(f"{len(manifest)-1} parts, {offset} bytes, sha256 {digest.hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("proof", "lengths", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    split(args.proof, args.lengths, args.output)
