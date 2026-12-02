"""Restore one source layer from a checkout. Every generated source is checked by SHA-256."""
import argparse
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
repo = here.parents[1]
layers = json.loads((here / 'sources.json').read_text())

def digest(data):
    return hashlib.sha256(data).hexdigest()

def save_checked(path, data, expected):
    if digest(data) != expected:
        raise ValueError(f'Input fingerprint mismatch for {path.name}')
    if path.exists() and path.read_bytes() != data:
        raise FileExistsError(f'Destination contains different content: {path}')
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists():
        path.write_bytes(data)

def external_file(folder, key, relative, expected):
    src = folder / key / relative
    data = src.read_bytes()
    if digest(data) != expected:
        raise ValueError(f'Wrong upstream revision or file: {key}/{relative}')
    return data

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('version', choices=sorted(layers))
    ap.add_argument('output', type=Path)
    ap.add_argument('--upstreams', type=Path, help='Parent of checkouts named as in upstream.json')
    ap.add_argument('--overlays', action='store_true', help='Also restore recorded compatibility edits')
    args = ap.parse_args()
    modules = layers[args.version]
    for name, spec in modules.items():
        if 'repository_path' in spec:
            data = (repo / spec['repository_path']).read_bytes()
        else:
            if args.upstreams is None:
                ap.error(f'{name} requires --upstreams')
            chunks = []
            for op in json.loads((here / spec['recipe']).read_text()):
                if 'text' in op:
                    chunks.append(op['text'].encode())
                else:
                    block = external_file(args.upstreams, op['upstream'], op['path'], op['source_sha256'])
                    chunks.append(block[op['first_byte']:op['end_byte']])
            data = b''.join(chunks)
        save_checked(args.output / Path(*name.split('.')).with_suffix('.lean'), data, spec['sha256'])
    if args.overlays:
        if args.upstreams is None:
            ap.error('--overlays requires --upstreams')
        for edit in json.loads((here / 'recipes/upstream-edits.json').read_text()):
            if edit['version'] != args.version:
                continue
            data = external_file(args.upstreams, edit['upstream'], edit['path'], edit['base_sha256'])
            lines = data.decode().splitlines(keepends=True)
            out = []
            for op in edit['operations']:
                if 'text' in op:
                    out.append(op['text'])
                else:
                    start, end = op['lines']
                    out.append(''.join(lines[start:end]))
            save_checked(args.output / edit['path'], ''.join(out).encode(), edit['result_sha256'])
    print(f'Restored {len(modules)} project modules for Lean {args.version}.')

if __name__ == '__main__':
    main()
